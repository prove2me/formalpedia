-- Prove2me | Theorems.hex_d1.hex_b9.Thm_SimpleOmega94_local_conc_step6
-- name    : SimpleOmega94.local_conc_step6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T20:03:22.564265+00:00
-- url     : https://prove2.me/theorems/d1b9b113-3431-5b9a-81e9-bee790410f05
-- title:
--   Bulk-Remainder Network Factorization, Elias-Gamma Codecs, and Sphere-B Seam Clearance
-- statement:
--   This helper theorem provides three self-contained structural engines for Lemma 7.5 (`SimpleOmega94.local_arity_concentration`):
--
--   1. **Bulk + remainder input factorization `(6a)`:** For any arity parameters $D, g \ge 1$, color count $\mathrm{numCols}$, and injective strict-partition encoding $\mathrm{encOfQ} : \{0,1\}^q \hookrightarrow \mathrm{StrictPart}(h(q))$, set $s_{\mathrm{cell}} := 1 + 100 D + g$. There exist purely local constructors `locQ`, `locNbrCol`, `locForm`, and `locVertBulk` (each depending only on a single host cell's local color, neighbor-presence mask, slot occupancy/anchor flags, and local quotient bundle table $Q_{\mathrm{loc}}$) such that for **every** canonically bundled input network $\mathcal{N} : \mathrm{TensorNet}\,K\,n_{\mathrm{ext}}$ on a distance-$2$-colored host graph of max degree $\le g$ and every $R \ge 1$, splitting each bundle width $w = R \cdot (w / R) + (w \bmod R)$ into $R$ bulk species and $w \bmod R$ remainder wires yields the exact contraction identity:
--      $$
--      \mathcal{N}.\mathrm{eval}(x) \;=\; \sum_{\mathrm{assignRem}} \sum_{I_{\mathrm{seam}}} \sum_{I_{\mathrm{vert}}} \left(\prod_{v} \mathrm{locVertBulk}_v\bigl(x|_{\mathrm{ext}(v)}, \mathrm{assignRem}|_{\mathrm{rem}(v)}, I_{\mathrm{vert}}(v)\bigr)\right) \left(\prod_{h} \prod_{sp=0}^{R-1} \mathrm{locForm}_h\bigl(\mathrm{cellTuple}(I_{\mathrm{seam}}, I_{\mathrm{vert}}, h, sp)\bigr)\right).
--      $$
--
--   2. **Exact `Fintype` binary codec and prefix-free Elias-gamma header codec `(6b)`:** Every finite type $\alpha$ with $|\alpha| \le 2^L$ admits an injective $L$-bit codec `(enc, dec)` with exact inversion, and for any $C_D \ge 1$ there exists a prefix-free Elias-gamma header codec `(packHdr, unpackHdr)` encoding $(T, \mathrm{numCols}, \mathrm{payload})$ with $\mathrm{numCols} \le C_D$ into at most $2(\lfloor \log_2 T \rfloor + 1) + (\lfloor \log_2 C_D \rfloor + 1) + |\mathrm{payload}| + 2$ bits.
--
--   3. **Pure Sphere-B seam-clearance loop `(6c)`:** Over $K / \mathbb{F}_p$ with injective sites $\zeta : \mathrm{Fin}\,S \to K$, active set $\mathrm{activeB}$, and distinct $v_{\mathrm{start}}, o_c \in \mathrm{activeB}$, iterating the coupled departure kernel (`local_conc_step5.1` with $R = 0$, $\mathrm{seams} = \emptyset$, $L_{\mathrm{cut}} = 1$) clears site $v_{\mathrm{start}}$ to collector $o_c$ in at most $S$ steps along injective visited paths `seq` terminating at $o_c$, preserving twin parity, depending only on $I_B$ at $\{v_{\mathrm{start}}, o_c\} \cup \{\mathrm{seq}_t : t < k\}$, and bounding the final collector energy by $E_B(o_c) + E_B(v_{\mathrm{start}}) + \sum_{t < k} E_B(\mathrm{seq}_t)$.
--
--   These three modules supply the input network factorization, universal symbol encoding, and Sphere-B seam-clearance engine needed for the final assembly of Lemma 7.5.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_53.hex_ec.Thm_SimpleOmega94_local_conc_step5
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 6 (Bulk+remainder input factorization, exact `Fintype` & Elias-gamma
codecs, and Sphere-B seam-clearance loop):**
Exports the three remaining structural engines for `Sol_SimpleOmega94_local_arity_concentration.lean`:
- **(6a)** Exact bulk+remainder decomposition of any canonically bundled input network `𝒩` into
  `R`-species local wire-gluing forms `locForm` and local bulk-table wrappers `locVertBulk`
  (both depending ONLY on a cell's local `initRule` data), together with the exact `TensorNet.eval`
  factorization.
- **(6b)** Generic exact `Fintype` binary codec (`Fintype.card α ≤ 2 ^ L`) and prefix-free
  Elias-gamma `(T, numCols)` header + payload `List Bool` codec for `evalSym`.
- **(6c)** Pure Sphere-B seam-clearance loop (iterating `local_conc_step5.1` with `R = 0`,
  `seams = ∅`, `L_cut = 1`) clearing any temporary seam Sphere-B leg `v_start` to collector `o_c`
  in `≤ S` steps with `E_final(o_c) ≤ E_B(o_c) + E_B(v_start) + ∑_{visited} E_B`. -/
theorem local_conc_step6 :
    -- (6a) Bulk + remainder factorization of a canonically bundled input network into local `L_h`
    (∀ (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g)
        (hOfQ : ℕ → ℕ) (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q)),
      let s_cell : ℕ := 1 + 100 * D + g
      ∃ (locQ :
            Fin numCols → (Fin numCols → Bool) →
            (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
            (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) →
            Fin s_cell → ℕ)
        (locNbrCol :
            Fin numCols → (Fin numCols → Bool) → Fin g → Option (Fin numCols))
        (locForm :
            ∀ (K : Type) [Field K]
              (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
              (vPres : Fin (100 * D) → Bool) (vAnc : Fin (100 * D) → Bool)
              (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
              (∀ s : Fin s_cell,
                StrictPart (hOfQ (locQ myCol nbrPres vPres vAnc Q_loc s))) → K)
        (locVertBulk :
            ∀ (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
              (myBW : Fin numCols → Fin (100 * D) → ℕ),
              ((Fin myDeg → Bool) → K) →
              (Fin myExtDeg → Bool) →
              (Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool) →
              (Fin R → StrictPart (hOfQ (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R))) → K),
        -- Basic local properties of `locQ` and `locNbrCol`
        (∀ myCol nbrPres vPres vAnc Q_loc,
          (∀ r₁ r₂ : Fin g, locNbrCol myCol nbrPres r₁ = locNbrCol myCol nbrPres r₂ →
            locNbrCol myCol nbrPres r₁ ≠ none → r₁ = r₂) ∧
          (∀ r : Fin g, ∀ c', locNbrCol myCol nbrPres r = some c' →
            c' ≠ myCol ∧ nbrPres c' = true) ∧
          ((Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
            ∀ c' : Fin numCols, c' ≠ myCol → nbrPres c' = true →
              ∃ r : Fin g, locNbrCol myCol nbrPres r = some c') ∧
          (∀ r : Fin g, locNbrCol myCol nbrPres r = none →
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ = 0) ∧
          (∀ r : Fin g, ∀ c', locNbrCol myCol nbrPres r = some c' →
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ =
              ∑ i : Fin (100 * D), ∑ j : Fin (100 * D),
                if vPres i = true then Q_loc i c' j else 0) ∧
          (∀ i : Fin (100 * D),
            locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + i.1, by omega⟩ =
              if vPres i = true ∧ vAnc i = false then
                ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i c' j
              else 0)) ∧
        -- Global factorization for every canonically bundled network and `R ≥ 1`
        ∀ (K : Type) [Field K] (R numHost nExt : ℕ), 1 ≤ R →
          ∀ (adj : Fin numHost → Fin numHost → Bool),
            (∀ u v, adj u v = adj v u) →
            (∀ u, adj u u = false) →
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
            ∀ (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v →
                (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
              ∀ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (_hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin (100 * D))
                (isAnchor : Fin numVerts → Bool)
                (extDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ),
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) →
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) →
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) →
                (∀ v, isAnchor v = false → extDeg v = 0) →
                (∀ u v, inBundleW u v = inBundleW v u) →
                (∀ u, inBundleW u u = 0) →
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) →
                (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) →
                (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) →
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = extDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                        (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = extDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                        (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) →
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) →
                let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
                  @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
                let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
                let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
                  match vertAt h i with | none => false | some v => isAnchor v
                let bwLoc (v : Fin numVerts) (c : Fin numCols) (j : Fin (100 * D)) : ℕ :=
                  match nbrOf (hostOf v) c with
                  | some h' => match vertAt h' j with
                    | some u => inBundleW v u
                    | none => 0
                  | none => 0
                let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c : Fin numCols)
                    (j : Fin (100 * D)) : ℕ :=
                  match vertAt h i with
                  | some v => bwLoc v c j / R
                  | none => 0
                let qV (v : Fin numVerts) : ℕ :=
                  ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j / R
                let remV (v : Fin numVerts) : ℕ :=
                  ∑ c : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c j % R
                let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
                let qSeam (e : SeamIdx) : ℕ :=
                  ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
                    ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
                      inBundleW v u / R
                let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
                  Fin (inBundleW p.1.1 p.1.2 % R)
                ∃ (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
                  (vRemEdge : ∀ v : Fin numVerts, Fin (remV v) → RemIdx)
                  (cellTuple :
                    (∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e))) →
                    (∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v))) →
                    ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin s_cell),
                      StrictPart (hOfQ (locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s))),
                  -- Exact local agreement on `locQ` and `cellTuple`
                  (∀ h : Fin numHost,
                    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = true →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = qV v) ∧
                    ((∀ v : Fin numVerts, hostOf v = h → isAnchor v = false) →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = 0) ∧
                    (∀ v : Fin numVerts, hostOf v = h → isAnchor v = false →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + (locIdx v).1, by omega⟩ = qV v) ∧
                    (∀ e : SeamIdx, ∀ r : Fin g,
                      ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
                       (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
                      locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨1 + 100 * D + r.1, by omega⟩ = qSeam e)) ∧
                  (∀ I_seam I_vert h sp,
                    (∀ v, hostOf v = h → isAnchor v = true →
                      (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (I_vert v sp).1) ∧
                    ((∀ v, hostOf v = h → isAnchor v = false) →
                      (cellTuple I_seam I_vert h sp ⟨0, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
                    (∀ i : Fin (100 * D),
                      (∀ v, hostOf v = h → locIdx v = i → isAnchor v = false →
                        (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (I_vert v sp).1) ∧
                      ((∀ v, hostOf v = h → locIdx v = i → isAnchor v = true) →
                        (cellTuple I_seam I_vert h sp ⟨1 + i.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1)) ∧
                    (∀ r : Fin g,
                      (locNbrCol (col h) (nbrPres h) r = none →
                        (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (encOfQ 0 Fin.elim0).1) ∧
                      (∀ e : SeamIdx,
                        ((e.1.1 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.2)) ∨
                         (e.1.2 = h ∧ locNbrCol (col h) (nbrPres h) r = some (col e.1.1))) →
                        (cellTuple I_seam I_vert h sp ⟨1 + 100 * D + r.1, by omega⟩).1 = (I_seam e sp).1))) ∧
                  (∀ v (p : Fin (deg v)) (hp : p.1 < extDeg v),
                    wire v p = Sum.inr (vExtBit v ⟨p.1, hp⟩)) ∧
                  (∀ v (q : Fin (remV v)),
                    (vRemEdge v q).1.1.1 = v ∨ (vRemEdge v q).1.1.2 = v) ∧
                  (∀ v : Fin numVerts, qV v = ∑ u : Fin numVerts, inBundleW v u / R) ∧
                  (∀ v : Fin numVerts, remV v = ∑ u : Fin numVerts, inBundleW v u % R) ∧
                  (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
                    let 𝒩 : TensorNet K nExt :=
                      { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
                        wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
                        table := tables }
                    𝒩.eval x =
                      ∑ assignRem : RemIdx → Bool,
                        ∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (hOfQ (qSeam e)),
                          ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (hOfQ (qV v)),
                            (∏ v : Fin numVerts,
                              locVertBulk K R (deg v) (extDeg v) (bwLoc v) (tables v)
                                (fun p => x (vExtBit v p))
                                (fun q => assignRem (vRemEdge v q))
                                (I_vert v)) *
                            (∏ h : Fin numHost,
                              ∏ sp : Fin R,
                                locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
                                  (cellTuple I_seam I_vert h sp)))) ∧
    -- (6b) Generic `Fintype` binary codec + prefix-free Elias-gamma `(T, numCols)` header codec
    ((∀ {α : Type} [Fintype α] {L : ℕ}, Fintype.card α ≤ 2 ^ L →
        ∃ (enc : α → (Fin L → Bool)) (dec : (Fin L → Bool) → Option α),
          (∀ a, dec (enc a) = some a) ∧
          (∀ bits a, dec bits = some a → bits = enc a)) ∧
     (∀ (C_D : ℕ), 1 ≤ C_D →
        ∃ (packHdr : ℕ → ℕ → List Bool → List Bool)
          (unpackHdr : List Bool → Option (ℕ × ℕ × List Bool)),
          (∀ T numCols payload, numCols ≤ C_D →
            unpackHdr (packHdr T numCols payload) = some (T, numCols, payload)) ∧
          (∀ T numCols payload, numCols ≤ C_D →
            (packHdr T numCols payload).length ≤
              2 * (Nat.log 2 T + 1) + (Nat.log 2 C_D + 1) + payload.length + 2))) ∧
    -- (6c) Pure Sphere-B seam-clearance loop (`R = 0, seams = ∅, L_cut = 1`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
       (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
       (activeB : Finset (Fin S)) (v_start o_c : Fin S)
       (_hv : v_start ∈ activeB) (_ho : o_c ∈ activeB) (_hne : v_start ≠ o_c),
       ∃ (clearEval :
           ∀ (R' : ℕ) (E_B : Fin S → ℕ)
             (k : ℕ) (seq : Fin k → Fin S) (eSeq : Fin k → ℕ),
             (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
             StrictPartPow (2 * R') (if _h0 : 0 < k then eSeq ⟨k - 1, by omega⟩ else 0) → K),
         -- `clearEval` only depends on `I_B` at `v_start`, `o_c`, and the visited sites `seq t` (`t < k - 1`)!
         (∀ R' E_B k seq eSeq I₁ I₂ F_o,
           (∀ u, (u = v_start ∨ u = o_c ∨ ∃ t : Fin k, t.1 + 1 < k ∧ seq t = u) → I₁ u = I₂ u) →
           clearEval R' E_B k seq eSeq I₁ F_o = clearEval R' E_B k seq eSeq I₂ F_o) ∧
         ∀ (R' : ℕ) (E_B : Fin S → ℕ) (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
           (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
           (∀ (u : Fin S) (r : Fin R'),
             (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
             (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
           let E_tot : ℕ := ∑ u ∈ activeB, E_B u
           (∏ sp' : Fin (2 * R'),
             pfaffianList (cauchyPairEntry ζ)
               (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                 (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
           ∑ k : Fin S,
             ∑ seq : Fin (k.1 + 1) → Fin S,
               ∑ eSeq : Fin (k.1 + 1) → Fin (E_tot + 1),
                 if (Function.Injective seq ∧
                     (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase v_start) ∧
                     seq ⟨k.1, by omega⟩ = o_c ∧
                     (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
                     (eSeq ⟨k.1, by omega⟩).1 ≤
                       E_B o_c + E_B v_start +
                         ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t)) then
                   ∑ F_o : StrictPartPow (2 * R') (eSeq ⟨k.1, by omega⟩).1,
                     if ∀ r : Fin R',
                         (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                         (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                       clearEval R' E_B (k.1 + 1) seq (fun t => (eSeq t).1) I_B
                         ⟨F_o.1, by simp [F_o.2]⟩ *
                       (∏ sp' : Fin (2 * R'),
                         pfaffianList (cauchyPairEntry ζ)
                           (cauchyVerts
                             (m := fun w =>
                               if w = o_c then ∑ i ∈ F_o.1 sp', (2 * i + 1)
                               else if w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then 0
                               else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                             (fun w =>
                               if ho' : w = o_c then ⟨F_o.1 sp', by simp [ho']⟩
                               else if hcl : w = v_start ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w then
                                 ⟨∅, by rw [if_neg ho', if_pos hcl]; simp⟩
                               else ⟨(I_B w).1 sp', by simp [ho', hcl]⟩)))
                     else 0
                 else 0) := by
  sorry

end SimpleOmega94
