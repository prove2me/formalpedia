-- Prove2me | Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
-- name    : SimpleOmega94.compression_prep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T15:59:44.439063+00:00
-- url     : https://prove2.me/theorems/a0245f0c-6e65-588e-bec2-25f8bd89ae05
-- title:
--   Stage-2 preparation machinery: power coloring, relay trees, seat compiler, arithmetic, and active chunk router
-- statement:
--   **Stage-2 Preparation Machinery for Proposition 7.6 and Theorem 7.1 (`compression_prep`):**
--
--   We establish five reusable graph-theoretic and tensor-network compilation primitives used to assemble the fixed compressed $k_1$-network $\mathcal{N}'$ in Proposition 7.6:
--
--   1. **Greedy power-graph coloring:** Every undirected loopless graph $\Gamma$ on `numHost` vertices of maximum degree $\le g$ admits a proper coloring of its $R$-th power $\Gamma^R$ in any `numCols` $\ge (g + 1)^R$ colors.
--   2. **Binary relay-tree degree-$\le 4$ reduction and canonical bundling:** Replacing non-kept incident edges at each vertex ($\le D_{\mathrm{rel}}$ relay ends, $\le 3$ kept edges) by a heap-indexed binary relay tree of depth $\le \lceil\log_2 D_{\mathrm{rel}}\rceil$ whose relay nodes are split into up to $S_{\mathrm{split}}$ parallel identity vertices per host cell produces a degree-$\le 4$ loopless host graph $\Gamma'$ whose canonically bundled $K$-network preserves exact evaluation, obeys all incidence and canonical port-ordering invariants of Lemma 7.5, leaves kept-edge widths unchanged, multiplies relay-edge widths by $\le 4(1 + \lceil\log_2 D_{\mathrm{rel}}\rceil) + 2$, and divides relay squared-degree overhead by $S_{\mathrm{split}}$.
--   3. **Seat-table modular network compiler:** Any modular network combining trivalent sub-networks and direct instances of $K_{\mathrm{seat}}$ universal seat tables $W_r$ over arbitrary shared fanout wires compiles into a single concrete `TensorNet K nExt` with exact evaluation, size $\le \sum_m (\mathrm{baseSize}_m + 3\,\mathrm{arity}_m) + |\mathrm{IntVar}| + n_{\mathrm{ext}}$, and every vertex either trivalent or an exact copy of some $W_r$.
--   4. **Trivalent integer arithmetic, binary-tree summation, and first-good selector:** Over every field $K$, $B$-bit addition, $B$-bit $\le$-comparison, $P$-input $B$-bit binary-tree summation, and $C_{\mathrm{cand}}$-candidate $L_c$-bit lexicographically-first-good selection have trivalent volume $O(B + 1)$, $O(B + 1)$, $O((P + 1)(B + 1))$, and $O((C_{\mathrm{cand}} + 1)(L_c + 1))$, respectively.
--   5. **Wide active-chunk bijection router:** Assuming the wide chunk-bijection bound (`compression_outer` Part (3)), the active-chunk multiset-bijection indicator on arbitrary $N_{\mathrm{src}}$ outgoing and $N_{\mathrm{dst}}$ incoming $(\mathrm{act}, w\text{-bit payload})$ slots has trivalent volume at most $C_{\mathrm{rt}} \max\{1, N_{\mathrm{src}}, N_{\mathrm{dst}}\}(w + 1) h_c^\zeta$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Stage-2 Preparation Machinery for Proposition 7.6 & Theorem 7.1 (`compression_prep`):**
Five reusable, standalone building blocks for assembling the fixed compressed `k₁`-network:
1. **Greedy power-graph coloring:** Any undirected loopless graph on `numHost` vertices of max
   degree `≤ g` admits a proper coloring of its `R`-th power (`walkReach R`) in any
   `numCols ≥ (g + 1) ^ R` colors.
2. **Binary relay-tree degree-`≤ 4` reduction & canonical bundling:** Replacing non-kept incident
   edges of each host vertex `v` (`≤ D_rel` relay ends, `≤ 3` kept edges) by a heap-indexed
   binary relay tree of depth `≤ Nat.clog 2 D_rel` whose relay nodes are split into at most
   `S_split` parallel identity vertices per host cell produces a loopless undirected host graph
   `Γ'` of max degree `≤ 4` such that, for any proper edge-coloring `col`, the resulting
   canonically bundled `TensorNet K nExt` preserves exact evaluation, satisfies all incidence
   and canonical `(col, locIdx, j)` port-ordering invariants of `local_arity_concentration`,
   leaves kept-edge wire width untouched, multiplies relay-edge wire width by at most
   `4 * (1 + Nat.clog 2 D_rel) + 2`, and divides relay squared-degree overhead by `S_split`.
3. **Seat-table modular network compiler (`AbstractSeatModNet`):** Compiles any modular network
   whose modules are either trivalent `TensorNet K (arity m)` sub-networks or direct instances
   of `K_seat` seat tables `W_seat r` (with arbitrary shared fanout on `IntVar ⊕ Fin nExt`)
   into a concrete `TensorNet K nExt` with exact evaluation, explicit size bound, and every
   vertex either trivalent (`deg ≤ 3`) or an exact instance of some `W_seat r`.
4. **Trivalent integer arithmetic, binary-tree summation, and first-good-candidate selector:**
   Absolute constant `C_arith ≥ 1` such that over every field `K`, `B`-bit addition (`addFun`),
   `B`-bit comparison (`leFun`), `P`-input `B`-bit binary-tree summation (`sumTreeFun`), and
   `C_cand`-candidate `L_c`-bit lexicographically-first-good selection (`firstGoodFun`) have
   trivalent volume `O(B + 1)`, `O(B + 1)`, `O((P + 1) * (B + 1))`, and
   `O((C_cand + 1) * (L_c + 1))` respectively.
5. **Wide active-chunk bijection router:** Assuming the `bijFun` bound from `compression_outer`
   Part (3), for arbitrary `N_src, N_dst, w` (`1 ≤ N_src + N_dst`, `h_c = max 1 (Nat.clog 2
   (max N_src N_dst))`, `h_c ^ a ≤ w + 1`), the active-chunk multiset-bijection indicator on
   `N_src` outgoing and `N_dst` incoming `(act, w-bit payload)` slots has trivalent volume
   `≤ C_rt * (max 1 (max N_src N_dst)) * (w + 1) * h_c ^ ζ`. -/
theorem compression_prep :
    -- =========================================================================
    -- PART 1: Greedy proper coloring of `Γ^R` in `(g + 1)^R` colors
    -- =========================================================================
    (∀ (numHost g R numCols : ℕ), (g + 1) ^ R ≤ numCols →
      ∀ (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∃ col : Fin numHost → Fin numCols,
          ∀ u v, u ≠ v → walkReach R u v → col u ≠ col v) ∧
    -- =========================================================================
    -- PART 2: Binary relay-tree degree-≤ 4 reduction & canonical bundling
    -- =========================================================================
    (∀ (K : Type) [Field K] (nExt H E D_rel S_split : ℕ),
      1 ≤ D_rel → 1 ≤ S_split →
      ∀ (isFrozen : Fin H → Bool)
        (extDeg : Fin H → ℕ)
        (extWire : ∀ v : Fin H, Fin (extDeg v) → Fin nExt)
        (_hExtInj : ∀ v₁ p₁ v₂ p₂, extWire v₁ p₁ = extWire v₂ p₂ →
          (⟨v₁, p₁⟩ : Σ v, Fin (extDeg v)) = ⟨v₂, p₂⟩)
        (_hExtFrz : ∀ v, isFrozen v = false → extDeg v = 0)
        (src dst : Fin E → Fin H)
        (width : Fin E → ℕ)
        (isKeep : Fin E → Bool)
        (_hKeepSimple : ∀ e, isKeep e = true → src e ≠ dst e)
        (_hKeepUnique : ∀ e₁ e₂, isKeep e₁ = true → isKeep e₂ = true →
          ((src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨ (src e₁ = dst e₂ ∧ dst e₁ = src e₂)) →
          e₁ = e₂)
        (_hKeepDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = true ∧ (src e = v ∨ dst e = v)).card ≤ 3)
        (_hRelDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel),
        let relWidth (v : Fin H) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ src e = v), width e) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ dst e = v), width e)
        let keepWidth (v : Fin H) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ src e = v), width e) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ dst e = v), width e)
        let L_t : ℕ := 1 + Nat.clog 2 D_rel
        ∃ (numHost : ℕ) (adj : Fin numHost → Fin numHost → Bool)
          (origHost : Fin H ↪ Fin numHost)
          (relayRoot : Fin numHost → Fin H),
          numHost ≤ H * (1 + 2 * D_rel) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
          (∀ v : Fin H, relayRoot (origHost v) = v) ∧
          (∀ (numCols : ℕ) (col : Fin numHost → Fin numCols),
            (∀ h₁ h₂, h₁ ≠ h₂ →
              (adj h₁ h₂ = true ∨ ∃ h₀, adj h₁ h₀ = true ∧ adj h₀ h₂ = true) →
              col h₁ ≠ col h₂) →
            ∀ (locCap : ℕ), S_split ≤ locCap →
              ∃ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin locCap)
                (isAnchor : Fin numVerts → Bool)
                (outExtDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ)
                (origVert : Fin H ↪ Fin numVerts),
                -- Canonical host & bundling invariants matching `local_arity_concentration`
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
                (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
                (∀ u v, inBundleW u v = inBundleW v u) ∧
                (∀ u, inBundleW u u = 0) ∧
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
                (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = outExtDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * locCap + (locIdx u').1 <
                        (col (hostOf u)).1 * locCap + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = outExtDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * locCap + (locIdx v').1 <
                        (col (hostOf v)).1 * locCap + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
                -- Structural size, degree, and squared-degree bounds
                (∀ v : Fin H, hostOf (origVert v) = origHost v ∧
                  isAnchor (origVert v) = isFrozen v ∧
                  outExtDeg (origVert v) = extDeg v ∧
                  deg (origVert v) = extDeg v + keepWidth v + relWidth v) ∧
                (∀ h : Fin numHost,
                  (Finset.univ.filter fun v => hostOf v = h).card ≤ S_split) ∧
                (∀ h : Fin numHost,
                  (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤
                    if h ∈ Set.range origHost then
                      extDeg (relayRoot h) + keepWidth (relayRoot h) + relWidth (relayRoot h)
                    else 2 * relWidth (relayRoot h)) ∧
                (∑ v : Fin numVerts, deg v) ≤
                  (∑ v : Fin H, extDeg v) +
                  2 * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true), width e) +
                  (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false), width e) ∧
                (∑ v : Fin numVerts, (deg v) ^ 2) ≤
                  (∑ v : Fin H, (extDeg v + keepWidth v + relWidth v) ^ 2) +
                  (4 * L_t * (∑ v : Fin H, (relWidth v) ^ 2)) / S_split +
                  16 * L_t * (∑ v : Fin H, relWidth v) +
                  8 * S_split * numHost ∧
                -- Exact table-preserving evaluation (relay vertices are pure `{0, 1}` identity tables)
                ∃ (portPerm : ∀ (v : Fin H),
                    Fin (deg (origVert v)) ≃
                      Fin (extDeg v) ⊕
                      (Σ' (e : Fin E) (_ : src e = v), Fin (width e)) ⊕
                      (Σ' (e : Fin E) (_ : dst e = v), Fin (width e)))
                  (relayTable : ∀ (v : Fin numVerts), v ∉ Set.range origVert →
                    (Fin (deg v) → Bool) → K),
                  (∀ v hv y, relayTable v hv y = 0 ∨ relayTable v hv y = 1) ∧
                  ∀ (table : ∀ v : Fin H,
                      (Fin (extDeg v) → Bool) →
                      ((e : Fin E) → src e = v → Fin (width e) → Bool) →
                      ((e : Fin E) → dst e = v → Fin (width e) → Bool) → K),
                    let Nout : TensorNet K nExt :=
                      { numVerts := numVerts
                        numIntEdges := numIntEdges
                        deg := deg
                        wire := wire
                        int_deg_le_two := hInt
                        ext_deg_le_one := hExt
                        table := fun v y =>
                          if hv : v ∈ Set.range origVert then
                            let v₀ := Classical.choose hv
                            have hveq : origVert v₀ = v := Classical.choose_spec hv
                            let y' : Fin (deg (origVert v₀)) → Bool := fun p =>
                              y (Fin.cast (congrArg deg hveq) p)
                            table v₀
                              (fun p => y' ((portPerm v₀).symm (Sum.inl p)))
                              (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inl ⟨e, he, b⟩))))
                              (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inr ⟨e, he, b⟩))))
                          else relayTable v hv y }
                    ∀ x : Fin nExt → Bool,
                      Nout.eval x =
                        ∑ assign : (e : Fin E) → Fin (width e) → Bool,
                          ∏ v : Fin H,
                            table v (fun p => x (extWire v p))
                              (fun e _ b => assign e b)
                              (fun e _ b => assign e b))) ∧
    -- =========================================================================
    -- PART 3: Seat-table modular network compiler (`AbstractSeatModNet`)
    -- =========================================================================
    (∀ (K : Type) [Field K] (nExt K_seat : ℕ)
      (u_seat : Fin K_seat → ℕ)
      (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
      (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
      (modKind : Mod → Option (Fin K_seat))
      (trivArity : Mod → ℕ)
      (trivNet : ∀ m : Mod, TensorNet K (trivArity m))
      (_hTriv : ∀ m : Mod, (trivNet m).isTrivalent),
      let arity (m : Mod) : ℕ :=
        match modKind m with
        | none => trivArity m
        | some r => u_seat r
      let modEval (m : Mod) : (Fin (arity m) → Bool) → K :=
        match h : modKind m with
        | none => fun y => (trivNet m).eval (fun p => y (Fin.cast (by simp [arity, h]) p))
        | some r => fun y => W_seat r (fun p => y (Fin.cast (by simp [arity, h]) p))
      let modBaseSize (m : Mod) : ℕ :=
        match modKind m with
        | none => (trivNet m).numVerts + (trivNet m).numIntEdges
        | some _ => 1
      ∀ (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt),
        ∃ N : TensorNet K nExt,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin nExt → Bool,
            N.eval x =
              ∑ assign : IntVar → Bool,
                ∏ m : Mod, modEval m (fun p => Sum.elim assign x (wire m p))) ∧
          N.size ≤ (∑ m : Mod, (modBaseSize m + 3 * arity m)) + Fintype.card IntVar + nExt) ∧
    -- =========================================================================
    -- PART 4: Trivalent arithmetic, binary-tree sum, and first-good selector
    -- =========================================================================
    (∃ C_arith : ℕ, 1 ≤ C_arith ∧
      ∀ (K : Type) [Field K],
        -- (4a) `B`-bit addition indicator: `a + b = c` (no overflow)
        (∀ B : ℕ,
          let addFun : (Fin (3 * B) → Bool) → K := fun x =>
            let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
            let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
            let c : Fin B → Bool := fun i => x ⟨2 * B + i.1, by omega⟩
            if bitsToNat a + bitsToNat b = bitsToNat c then 1 else 0
          netVol K addFun ≤ C_arith * (B + 1)) ∧
        -- (4b) `B`-bit `≤` comparison indicator: `out = decide (a ≤ b)`
        (∀ B : ℕ,
          let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
            let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
            let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
            let out : Bool := x ⟨2 * B, by omega⟩
            if out = decide (bitsToNat a ≤ bitsToNat b) then 1 else 0
          netVol K leFun ≤ C_arith * (B + 1)) ∧
        -- (4c) `P`-input `B`-bit binary-tree sum indicator: `∑ i, a i = tot`
        (∀ P B : ℕ,
          let sumTreeFun : (Fin ((P + 1) * B) → Bool) → K := fun x =>
            let a (i : Fin P) : Fin B → Bool :=
              fun b => x ⟨i.1 * B + b.1, by
                have h1 : (i.1 + 1) * B ≤ (P + 1) * B :=
                  Nat.mul_le_mul_right B (by omega)
                rw [Nat.add_mul, one_mul] at h1
                omega⟩
            let tot : Fin B → Bool := fun b => x ⟨P * B + b.1, by
              rw [Nat.add_mul, one_mul]; omega⟩
            if (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot then 1 else 0
          netVol K sumTreeFun ≤ C_arith * (P + 1) * (B + 1)) ∧
        -- (4d) `C_cand`-candidate `L_c`-bit lexicographically-first-good selector
        (∀ C_cand L_c : ℕ,
          let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
            let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
            let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
            if hlt : idx < C_cand then
              if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1
              else 0
            else 0
          netVol K firstGoodFun ≤ C_arith * (C_cand + 1) * (L_c + 1))) ∧
    -- =========================================================================
    -- PART 5: Wide active-chunk bijection router (arbitrary `N_src, N_dst`)
    -- =========================================================================
    (∀ (K : Type) [Field K] (a : ℕ) (C ζ : ℝ), 2 ≤ a → 0 < C → 0 < ζ →
      (∀ (h w : ℕ), 1 ≤ h → h ^ a ≤ w →
        let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
          let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
          let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
          if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0
        (netVol K bijFun : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      ∃ C_rt : ℝ, 0 < C_rt ∧
        ∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) := by
  sorry

end SimpleOmega94
