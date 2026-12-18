-- Prove2me | Theorems.hex_a5.hex_11.Thm_EFXMultigraph_observation_3_2
-- name    : EFXMultigraph.observation_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:32.18349+00:00
-- url     : https://prove2.me/theorems/a5119c6c-10f0-5daa-bae6-984a74164618
-- title:
--   Observation 3.2 — A_i(X) is unallocated; C_i(X), D_i(X) unallocated for resented i on no resent path of length two (corrected)
-- statement:
--   Observation 3.2 (arXiv:2606.18665v1, p. 11), corrected. For every basic allocation $X$ and every agent $i$, $A_i(X)$ is unallocated in $X$. Moreover, for every resented agent $i$ whose resenter is non-resented and who resents nobody (in particular for every resented agent of a height-one allocation), $C_i(X)$ and $D_i(X)$ are unallocated in $X$.
--
--   Differences from the source:
--   - correction: for every basic allocation and every resented agent i, C_i(X) and D_i(X) are unallocated → the second part is stated for every resented agent i of a basic allocation whose resenter is non-resented and who resents nobody (always the case in a height-one allocation); the first part, A_i(X) unallocated, is kept for every basic allocation; reason: counterexample (DISPROOF.md, tools/obs_3_2_counterexample.py): three agents w, u, i, one edge per pair, additive values, X_w = {e_wi}, X_u = {e_wu}, X_i = {e_ui} is basic with w → u → i; C_i(X) ⊇ a_{i,u} = X_i (resenter u of i is resented) and C_u(X) ⊇ a_{u,i} = X_i (u resents i) are allocated. Under the two added conditions, for j ∈ R(X), j ≠ i, neither X_i = a_{i,k} nor X_j = a_{j,l} meets E_{i,j}, so a_{i,j} and b_{j,i} are unallocated; the excluded cases are exactly the resented agents on a resent path of length two, where the claim fails
-- source:
--   arXiv:2606.18665v1, Observation 3.2, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation 3.2 (arXiv:2606.18665v1, p. 11), corrected. For every basic allocation `X` and
every agent `i`, `A_i(X)` is unallocated in `X`. Moreover, for every resented agent `i` whose
resenter is non-resented and who resents nobody (i.e. `i` lies on no resent path of length two;
automatic when `X` is height-one), `C_i(X)` and `D_i(X)` are unallocated in `X`. (As printed, the
second part is stated for every resented agent of every basic allocation; it fails when the
resenter of `i` is itself resented or when `i` resents somebody, see DISPROOF.md.) -/
theorem observation_3_2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) :
    (∀ i, Disjoint (Aset U X i) (allocated X)) ∧
    (∀ i, IsResented U X i → (∀ k, Resents U X k i → ¬ IsResented U X k) →
      (∀ y, ¬ Resents U X i y) →
      Disjoint (Cset U X i) (allocated X) ∧ Disjoint (Dset U X i) (allocated X)) := by sorry

end EFXMultigraph
