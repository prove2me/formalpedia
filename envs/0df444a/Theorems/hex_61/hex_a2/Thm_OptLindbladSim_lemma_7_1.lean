-- Prove2me | Theorems.hex_61.hex_a2.Thm_OptLindbladSim_lemma_7_1
-- name    : OptLindbladSim.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:05.755593+00:00
-- url     : https://prove2.me/theorems/61a2b4ac-2a36-5046-84fc-3a6c66c3fd5e
-- title:
--   Lemma 7.1 — OAA for isometries: ι_out†U_ampι_in = (3/2)W̃ − (1/2)W̃W̃†W̃ and ‖U_ampι_in − ι_outW‖ ≤ 5η when ‖W̃ − W‖ ≤ η ≤ 1/8
-- statement:
--   Let $(V,\iota_{\rm in},\iota_{\rm out})$ be a normalization-2 projected unitary encoding of a map $\widetilde W:\mathcal H_S\to P$ (all spaces finite-dimensional) and $U_{\rm amp}=-V(2\Pi_{\rm in}-I)V^\dagger(2\Pi_{\rm out}-I)V$ (84). Then $\iota_{\rm out}^\dagger U_{\rm amp}\iota_{\rm in}=\frac32\widetilde W-\frac12\widetilde W\widetilde W^\dagger\widetilde W$ (85), and for every isometry $W:\mathcal H_S\to P$ and every real $\eta$ with $\|\widetilde W-W\|\le\eta\le1/8$, $\|U_{\rm amp}\iota_{\rm in}-\iota_{\rm out}W\|\le5\eta$ (86).
--
--   Differences from the source:
--   - generalization: (V, ι_in, ι_out) the encoding of W̃_J from Proposition 6.4, W_J the isometry (25) → any normalization-2 projected unitary encoding of any W̃ and any isometry W, on any finite-dimensional spaces; reason: the proof (pp. 29-30) uses only the encoding identity, unitarity of V, the isometries and W†W = I; brief: allowed generalization
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 7.1, p. 29

import Definitions.hex_d9.hex_95.Def_OptLindbladSim_Amplification

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma 7.1 (Oblivious amplitude amplification for isometries), arXiv:2609.18757v2, p. 29, for
every normalization-2 projected unitary encoding `(V, ι_in, ι_out)` of a map `W̃ : H_S → H_J`:
`ι_out† U_amp ι_in = (3/2)W̃ − (1/2)W̃W̃†W̃` (85), and for every isometry `W` and every `η` with
`‖W̃ − W‖ ≤ η ≤ 1/8`, `‖U_amp ι_in − ι_out W‖ ≤ 5η` (86). -/
theorem lemma_7_1 {Wk ι P : Type} [Fintype Wk] [Fintype ι] [Fintype P] [DecidableEq Wk]
    [DecidableEq ι] [DecidableEq P] (V : Op Wk) (ιin : Matrix Wk ι ℂ) (ιout : Matrix Wk P ℂ)
    (Wt : Matrix P ι ℂ) (hV : IsProjUnitaryEnc V ιin ιout 2 Wt) :
    ιoutᴴ * (Uamp V ιin ιout * ιin) = (3 / 2 : ℂ) • Wt - (1 / 2 : ℂ) • (Wt * (Wtᴴ * Wt)) ∧
    ∀ (W : Matrix P ι ℂ) (η : ℝ), IsIsometry W → spectral (Wt - W) ≤ η → η ≤ 1 / 8 →
      spectral (Uamp V ιin ιout * ιin - ιout * W) ≤ 5 * η := by sorry

end OptLindbladSim
