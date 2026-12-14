-- Prove2me | Theorems.hex_92.hex_52.Thm_SimpleOmega94_local_conc_step4
-- name    : SimpleOmega94.local_conc_step4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:05:37.37046+00:00
-- url     : https://prove2.me/theorems/92525e10-a156-5b1a-a1c7-a2fd3e012189
-- title:
--   Graph Locality, Canonical Bundled Builder, Padded Gather Trees, and Chunked Cell Planting
-- statement:
--   This helper theorem collects four self-contained combinatorial and algebraic building blocks required for the final assembly of Lemma 7.5 (`SimpleOmega94.local_arity_concentration`):
--
--   1. **Graph locality and $1$-step Linial $q^2$-coloring reduction `(4a)`:** For any maximum degree $g \ge 1$, radius $R_{\mathrm{rad}} \ge 1$, and threshold $C_{D,0} \ge 1$, there exist a prime $q \ge 1$ and constant $C_D \ge \max(C_{D,0}, (g + 1)^{2 R_{\mathrm{rad}}} + 1, (q^2 + 2) R_{\mathrm{rad}})$ together with a deterministic local coloring rule `linialColor` such that on every loopless undirected graph of degree $\le g$, balls of radius $k$ have cardinality at most $(g + 1)^k$, `walkReach` is reflexive, monotone, transitive, and symmetric, and any proper distance-$2 R_{\mathrm{rad}}$ coloring with $\mathrm{numCols} \le C_D$ colors is mapped locally to a proper distance-$2 R_{\mathrm{rad}}$ coloring using $q^2$ colors.
--
--   2. **Canonical bundled output network builder `(4b)`:** Given a loopless undirected graph of host vertices with a proper distance-$2$ coloring `col`, together with symmetric local slot specifications `(occ, isFrz, extCnt, extBit, nbrBW)` assigning external port labels and inter-slot bundle widths between adjacent or co-located host slots, there exists a bundled tensor network `(outNumVerts, outNumIntEdges, outNumBundles, outDeg, outWire, outSlot, outFrozen, outBundle)` with an explicit edge bijection `edgeEquiv` placing external ports in $[0, \mathrm{extCnt})$ and internal bundle ports in exact canonical lexicographic `(color, slot)` order with every internal edge of degree $2$ between distinct adjacent/co-located vertices.
--
--   3. **Balanced binary gather tree with $w_{\min}$-padded dummy wires `(4c)`:** For any $k \ge 1$ bundles of widths $w_0, \dots, w_{k-1}$ and minimum pad width $w_{\min} \ge 1$, there exists a binary tree of at most $2k$ nodes and at most $2k$ internal edges (each of width $\ge w_{\min}$ and node bundle-degree $\le 3$) whose maximum node arity is at most $2 \sum_i w_i + 3 w_{\min}$ and total arity is at most $(2 \lfloor \log_2 k \rfloor + 3) \sum_i w_i + 6 k w_{\min}$, such that every hub table $T$ factors exactly over the gather tree while zero-clamping the dummy padding bits.
--
--   4. **Twin-paired $M_{\mathrm{ch}}$-chunked cell planting identity `(4d)`:** Over a finite extension $K / \mathbb{F}_p$, given injective planting/decoupling parameters $(z_P, \xi_P, \xi)$ with nonvanishing $\xi_P$-Schur Pfaffians, a uniform decoupling bound of rank $\le N_{\max}$ for $d$-fold tensor powers, and a cell table $L$ in the Schur-Pfaffian span of $\mathrm{append}(z_P, \xi_P)$ supported on even subsets of size $\le N_{\mathrm{gen}} = \sum_i \lfloor \sqrt{h_{\mathrm{sp}}(i)} \rfloor$, the $R$-fold tensor power $\prod_{sp=0}^{R-1} L(I_{sp})$ (with $R = R_{\mathrm{blk}} M_{\mathrm{ch}} b$) decomposes as a sum over chunk histograms `hist`, decoupling branches `s_br`, and even chunk energies `(E_A_ch, E_B_ch)` of products across the $M_{\mathrm{ch}}$ chunks of twin-paired Schur-Pfaffian contractions with selector width $\mathrm{selW} \le R_{\mathrm{blk}} \bigl(\nu (\lfloor \log_2(b+1) \rfloor + 1) + \nu (\lfloor \log_2(M_{B,\max} + 1) \rfloor + 1)\bigr)$.
--
--   These four modules provide the locality/coloring discipline, canonical bundled graph construction, arity-safe gather trees, and multi-chunk algebraic planting identity used in the final assembly of Lemma 7.5.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_ca.hex_79.Thm_SimpleOmega94_local_conc_step2
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 4 (Graph locality & Linial `q^2`-coloring, canonical bundled network
builder, balanced binary gather trees with `w_min` padding, and twin-paired chunked cell
planting):**
Self-contained combinatorial and algebraic building blocks used by `Sol_SimpleOmega94_local_arity_concentration.lean`:
- **(4a)** `walkReach` symmetry/transitivity/ball-cardinality `(g + 1)^k` and 1-step deterministic
  Linial polynomial `q^2`-coloring reduction on `Γ^(2 R_rad)` with `(q^2 + 2) * R_rad ≤ C_D`.
- **(4b)** Canonical bundled `TensorNet` builder from symmetric local slot specs
  `(occ, isFrz, extCnt, extBit, nbrBW)` with explicit edge bijection `edgeEquiv` and exact
  canonical lexicographic port offsets, `outBundle` structure, and degree-2 edge pairing.
- **(4c)** Midpoint-split balanced binary gather tree on `k ≥ 1` bundles with `w_min`-padded dummy
  wires: `≤ 2 * k` nodes, bundle degree `≤ 3`, node arity `≤ 2 * ∑ w + 3 * w_min`, total arity
  `≤ (2 * Nat.log 2 k + 3) * ∑ w + 4 * k * w_min`, and exact wire-contraction identity.
- **(4d)** Twin-paired `M_ch`-chunked cell planting identity over a finite extension `k₁ / ZMod p`
  combining `pfaffian_planting_span` (with nonvanishing `ξ^P` Schur Pfaffians for twin parity)
  and uniform `local_conc_step2(4b)` decoupling `J_τ^{⊗ d} ≤ N_max · (S_τ^{(2)})^{⊗ d}`. -/
theorem local_conc_step4 :
    -- (4a) `walkReach` ball bounds + 1-step deterministic Linial `q^2`-coloring reduction
    (∀ (g R_rad C_D_0 : ℕ), 1 ≤ g → 1 ≤ R_rad → 1 ≤ C_D_0 →
      ∃ (q C_D : ℕ)
        (linialColor : ∀ (numCols : ℕ), numCols ≤ C_D →
          Fin numCols → (Fin numCols → Bool) → Fin (q ^ 2)),
        Nat.Prime q ∧ 1 ≤ q ∧ C_D_0 ≤ C_D ∧
        (g + 1) ^ (2 * R_rad) + 1 ≤ C_D ∧
        (q ^ 2 + 2) * R_rad ≤ C_D ∧
        ∀ (numHost numCols : ℕ) (hnc : numCols ≤ C_D)
          (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
            Nat.rec (fun u v => u = v)
              (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
          (∀ (k : ℕ) (u : Fin numHost),
            (@Finset.filter (Fin numHost) (fun v => walkReach k u v) (Classical.decPred _)
              Finset.univ).card ≤ (g + 1) ^ k) ∧
          (∀ (k : ℕ) (u : Fin numHost), walkReach k u u) ∧
          (∀ (k₁ k₂ : ℕ) (u v : Fin numHost), k₁ ≤ k₂ → walkReach k₁ u v → walkReach k₂ u v) ∧
          (∀ (k₁ k₂ : ℕ) (u v w : Fin numHost), walkReach k₁ u v → walkReach k₂ v w → walkReach (k₁ + k₂) u w) ∧
          (∀ (k : ℕ) (u v : Fin numHost), walkReach k u v → walkReach k v u) ∧
          ∀ (col : Fin numHost → Fin numCols),
            (∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col u ≠ col v) →
            let col' : Fin numHost → Fin (q ^ 2) := fun h =>
              linialColor numCols hnc (col h)
                (fun c => @decide (∃ h' : Fin numHost, walkReach (2 * R_rad) h h' ∧ col h' = c)
                  (Classical.propDecidable _))
            ∀ u v, u ≠ v → walkReach (2 * R_rad) u v → col' u ≠ col' v) ∧
    -- (4b) Canonical bundled output network builder from symmetric local slot specs
    (∀ (numHost numCols D_c nExt : ℕ), 1 ≤ D_c →
      ∀ (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        ∀ (col : Fin numHost → Fin numCols),
          (∀ u v, u ≠ v →
            (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
          ∀ (occ : Fin numHost → Fin D_c → Bool)
            (isFrz : Fin numHost → Fin D_c → Bool)
            (extCnt : Fin numHost → Fin D_c → ℕ)
            (extBit : ∀ h s, Fin (extCnt h s) → Fin nExt)
            (nbrBW : Fin numHost → Fin D_c → Fin numCols × Fin D_c → ℕ),
            (∀ h₁ s₁ p₁ h₂ s₂ p₂,
              occ h₁ s₁ = true → occ h₂ s₂ = true →
              extBit h₁ s₁ p₁ = extBit h₂ s₂ p₂ →
              h₁ = h₂ ∧ s₁ = s₂ ∧ p₁.1 = p₂.1) →
            (∀ h s, occ h s = true → nbrBW h s (col h, s) = 0) →
            (∀ h s c' s', occ h s = true → 0 < nbrBW h s (c', s') →
              ∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c' ∧
                occ h' s' = true ∧ nbrBW h' s' (col h, s) = nbrBW h s (c', s')) →
            ∃ (outNumVerts outNumIntEdges outNumBundles : ℕ)
              (outDeg : Fin outNumVerts → ℕ)
              (outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt)
              (outInt : ∀ e : Fin outNumIntEdges,
                (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                  outWire vp.1 vp.2 = Sum.inl e).card ≤ 2)
              (outExt : ∀ b : Fin nExt,
                (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                  outWire vp.1 vp.2 = Sum.inr b).card ≤ 1)
              (outSlot : Fin outNumVerts → Fin numHost × Fin D_c)
              (outFrozen : Fin outNumVerts → Bool)
              (outBundle : Fin outNumIntEdges → Fin outNumBundles)
              (edgeEquiv :
                Fin outNumIntEdges ≃
                  Σ p : Fin outNumVerts × Fin outNumVerts,
                    Fin (if p.1.1 < p.2.1 ∧
                            ((outSlot p.1).1 = (outSlot p.2).1 ∨
                              adj (outSlot p.1).1 (outSlot p.2).1 = true)
                         then nbrBW (outSlot p.1).1 (outSlot p.1).2
                           (col (outSlot p.2).1, (outSlot p.2).2)
                         else 0)),
              Function.Injective outSlot ∧
              (∀ h s, occ h s = false → ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)) ∧
              (∀ h s, occ h s = true →
                ∃ v : Fin outNumVerts,
                  outSlot v = (h, s) ∧
                  outFrozen v = isFrz h s ∧
                  outDeg v = extCnt h s + ∑ cs : Fin numCols × Fin D_c, nbrBW h s cs ∧
                  (∀ p : Fin (outDeg v), p.1 < extCnt h s ↔ ∃ b, outWire v p = Sum.inr b) ∧
                  (∀ (p : Fin (outDeg v)) (hp : p.1 < extCnt h s),
                    outWire v p = Sum.inr (extBit h s ⟨p.1, hp⟩))) ∧
              (∀ (h : Fin numHost) (s : Fin D_c) (v : Fin outNumVerts)
                  (c' : Fin numCols) (s' : Fin D_c) (h' : Fin numHost) (v' : Fin outNumVerts),
                outSlot v = (h, s) → (h' = h ∨ adj h h' = true) → col h' = c' →
                outSlot v' = (h', s') → v' ≠ v →
                (Finset.univ.filter (fun e : Fin outNumIntEdges =>
                  (∃ p, outWire v p = Sum.inl e) ∧ (∃ q, outWire v' q = Sum.inl e))).card =
                  nbrBW h s (c', s') ∧
                ∀ j : ℕ, j < nbrBW h s (c', s') →
                  ∃ (e : Fin outNumIntEdges) (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
                    pv.1 = extCnt h s +
                      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                        cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1),
                        nbrBW h s cs') + j ∧
                    pv'.1 = extCnt h' s' +
                      (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin D_c =>
                        cs'.1.1 * D_c + cs'.2.1 < (col h).1 * D_c + s.1),
                        nbrBW h' s' cs') + j ∧
                    outWire v pv = Sum.inl e ∧ outWire v' pv' = Sum.inl e ∧
                    (v.1 < v'.1 → (edgeEquiv e).1 = (v, v') ∧ (edgeEquiv e).2.1 = j) ∧
                    (v'.1 < v.1 → (edgeEquiv e).1 = (v', v) ∧ (edgeEquiv e).2.1 = j)) ∧
              (∀ v₁ p₁ v₂ p₂ e,
                outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                (outSlot v₁).1 = (outSlot v₂).1 ∨ adj (outSlot v₁).1 (outSlot v₂).1 = true) ∧
              (∀ v₁ p₁ v₂ p₂ e,
                outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ → v₁ ≠ v₂) ∧
              (∀ v : Fin outNumVerts,
                (Finset.univ.filter fun b : Fin outNumBundles =>
                  ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card =
                (Finset.univ.filter fun cs : Fin numCols × Fin D_c =>
                  0 < nbrBW (outSlot v).1 (outSlot v).2 cs).card) ∧
              (∀ b : Fin outNumBundles,
                ∃ u v : Fin outNumVerts, u ≠ v ∧
                  (∀ e : Fin outNumIntEdges, outBundle e = b →
                    ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
                  (Finset.univ.filter fun e => outBundle e = b).card =
                    nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2) ∧
                  0 < nbrBW (outSlot u).1 (outSlot u).2 (col (outSlot v).1, (outSlot v).2))) ∧
    -- (4c) Balanced binary gather tree with `w_min`-padded dummy wires
    (∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ) (w_min : ℕ), 1 ≤ w_min →
      ∃ (nNodes nInt : ℕ)
        (rootIdx : Fin nNodes)
        (leafIdx : Fin k → Fin nNodes)
        (edgeEnd : Fin nInt → Fin nNodes × Fin nNodes)
        (edgeW : Fin nInt → ℕ),
        nNodes ≤ 2 * k ∧
        nInt ≤ 2 * k ∧
        Function.Injective leafIdx ∧
        (∀ e, (edgeEnd e).1 ≠ (edgeEnd e).2) ∧
        (∀ e₁ e₂, edgeEnd e₁ = edgeEnd e₂ → e₁ = e₂) ∧
        (∀ e, w_min ≤ edgeW e) ∧
        (∀ u : Fin nNodes,
          (Finset.univ.filter fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u).card +
          (Finset.univ.filter fun i : Fin k => leafIdx i = u).card ≤ 3) ∧
        (∀ u : Fin nNodes,
          (∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min) ≤
            2 * (∑ i : Fin k, w i) + 3 * w_min) ∧
        ((∑ u : Fin nNodes,
          ((∑ e ∈ Finset.univ.filter (fun e : Fin nInt => (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u),
            edgeW e) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin k => leafIdx i = u), max (w i) w_min))) ≤
          (2 * Nat.log 2 k + 3) * (∑ i : Fin k, w i) + 6 * k * w_min) ∧
        ∀ (K : Type) [Field K]
          (hubTable : (∀ i : Fin k, Fin (w i) → Bool) → K),
          ∃ (nodeTable : ∀ (u : Fin nNodes),
              (∀ e : Fin nInt, (edgeEnd e).1 = u ∨ (edgeEnd e).2 = u → Fin (edgeW e) → Bool) →
              (∀ i : Fin k, leafIdx i = u → Fin (max (w i) w_min) → Bool) → K),
            (∀ (ext : ∀ i : Fin k, Fin (max (w i) w_min) → Bool),
              (∑ assign : ∀ e : Fin nInt, Fin (edgeW e) → Bool,
                ∏ u : Fin nNodes,
                  nodeTable u (fun e _ => assign e) (fun i _ => ext i)) =
              if ∀ (i : Fin k) (p : Fin (max (w i) w_min)), w i ≤ p.1 → ext i p = false then
                hubTable (fun i p => ext i ⟨p.1, lt_of_lt_of_le p.2 (le_max_left _ _)⟩)
              else 0)) ∧
    -- (4d) Twin-paired `M_ch`-chunked cell planting identity over a finite extension `K / ZMod p`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
        (s_cell M_gen : ℕ), 1 ≤ s_cell → 1 ≤ M_gen →
      let ν := s_cell * M_gen
      ∀ (hν : 1 < ν)
        (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (ξ : Fin ν → K),
        Function.Injective (Fin.append z_P ξ_P) →
        Function.Injective ξ →
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ_P) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
        ∀ (b N_max : ℕ), 1 ≤ b → 1 ≤ N_max →
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
          (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
            ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
              let M_κ : Fin ν → ℕ := fun κ =>
                Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
              ∃ L : ∀ κ : Fin ν, Fin N_max →
                  ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
                ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                  (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                    ∑ s : Fin N_max,
                      ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                        ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                          ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                            (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                            (∏ r : Fin d,
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
          ∀ (R_blk M_ch : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
            let R' := R_blk * M_ch
            let R := R' * b
            ∀ (h_sp : Fin s_cell → ℕ),
              (∀ i : Fin s_cell, h_sp i % 2 = 0 ∧ h_sp i < 2 * M_gen) →
              ∀ (L : (∀ i : Fin s_cell, StrictPart (h_sp i)) → K),
                (∃ α : Finset (Fin ν) → K,
                  (∀ T : Finset (Fin ν), α T ≠ 0 →
                    T.card ≤ (∑ i : Fin s_cell, Nat.sqrt (h_sp i)) ∧ T.card % 2 = 0) ∧
                  ∀ I : ∀ i : Fin s_cell, StrictPart (h_sp i),
                    L I = ∑ T : Finset (Fin ν), α T *
                      pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun i =>
                            ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) →
                let N_gen := ∑ i : Fin s_cell, Nat.sqrt (h_sp i)
                let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
                let BType := Fin ν → Fin (b + 1)
                let E_B_tot_cap :=
                  Nat.ceil (2 * (R_blk : ℝ) *
                    (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                    (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
                ∃ (selW : ℕ)
                  (plantTable :
                    ∀ (hist : BType → Fin (R_blk + 1))
                      (s_br : BType → Fin N_max)
                      (E_A_ch : Fin ν → Fin (2 * R_blk * b + 1))
                      (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                      (κ : Fin ν),
                      (Fin selW → Bool) →
                      StrictPartPow (2 * (R_blk * b)) (E_A_ch κ).1 →
                      StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
                  selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) +
                    ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
                  ∀ (I : Fin R → ∀ i : Fin s_cell, StrictPart (h_sp i)),
                    (∏ sp : Fin R, L (I sp)) =
                      ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                        if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                          ∑ s_br : Fin M_ch → BType → Fin N_max,
                            ∑ E_A_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * b + 1),
                              ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                                if (∀ j : Fin M_ch,
                                      (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ 2 * R_blk * b * N_gen ∧
                                      (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                      (∀ κ : Fin ν, (E_A_ch j κ).1 % 2 = 0 ∧ (E_B_ch j κ).1 % 2 = 0)) then
                                  ∏ j : Fin M_ch,
                                    ∑ sel : Fin selW → Bool,
                                      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (2 * (R_blk * b)) (E_A_ch j κ).1,
                                        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                          if (∀ (κ : Fin ν) (r : Fin (R_blk * b)),
                                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                                (∑ x ∈ (F_A κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) ∧
                                             (∀ (κ : Fin ν) (r : Fin R_blk),
                                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2) then
                                            (∏ κ : Fin ν,
                                              plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                                sel (F_A κ) (F_B κ)) *
                                            (∏ sp : Fin (2 * (R_blk * b)),
                                              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                                (cauchyVerts
                                                  (m := Fin.append
                                                    (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                                  (Fin.addCases
                                                    (motive := fun x => StrictPart (Fin.append
                                                      (fun i => if sp.1 % 2 = 0 then h_sp i else 0)
                                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                    (fun i =>
                                                      if hpar : sp.1 % 2 = 0 then
                                                        ⟨(I ⟨j.1 * (R_blk * b) + sp.1 / 2, by
                                                          have hj := j.2; have hsp := sp.2
                                                          have hdiv : sp.1 / 2 < R_blk * b := by omega
                                                          have hR : R = M_ch * (R_blk * b) := by
                                                            dsimp only [R, R']; ring
                                                          rw [hR]
                                                          calc j.1 * (R_blk * b) + sp.1 / 2
                                                              < j.1 * (R_blk * b) + R_blk * b := by omega
                                                            _ = (j.1 + 1) * (R_blk * b) := by ring
                                                            _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩ i).1,
                                                          by simp [hpar, (I _ i).2]⟩
                                                      else ⟨∅, by simp [hpar]⟩)
                                                    (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                            (∏ sp' : Fin (2 * R_blk),
                                              pfaffianList (cauchyPairEntry ξ)
                                                (cauchyVerts
                                                  (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                          else 0
                                else 0
                        else 0) := by
  sorry

end SimpleOmega94
