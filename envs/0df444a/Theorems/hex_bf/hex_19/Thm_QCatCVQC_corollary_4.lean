-- Prove2me | Theorems.hex_bf.hex_19.Thm_QCatCVQC_corollary_4
-- name    : QCatCVQC.corollary_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:03.580476+00:00
-- url     : https://prove2.me/theorems/bf19460a-8da5-587f-8eb4-c728bffc6c4b
-- title:
--   Corollary 4 — high-acceptance states get estimates near 1
-- statement:
--   For every $|\phi\rangle$ with $\Pr[\mathrm{Accept}\leftarrow V(|\phi\rangle)]\ge1-\eta$, where $\sqrt\eta\le\epsilon/4$,
--
--   $$\Pr\big[|1-p|\ge\epsilon:(p,\rho)\leftarrow\mathsf{ValEst}^V(|\phi\rangle,\epsilon,\delta)\big]\le\delta+\sqrt\eta.$$
--
--   Differences from the source:
--   - encoding: ValEst of [CMSZ22] → the procedure recalled in the proof of Lemma 15 (QCatCVQC.Repair_Defs), discarding R and T; reason: the paper's own description; its 'R'' is a typo
--   - encoding: √η → hypothesis η ≥ 0; reason: √η is real only for η ≥ 0
--   - encoding: ε, δ accuracy parameters → 0 < ε ≤ 1, 0 < δ ≤ 1; reason: Lemma 13's ranges
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 79 (PDF 82), Corollary 4

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Corollary 4** (arXiv:2602.09282v2, p. 79, PDF 82). For any `|φ⟩` with
`Pr[Accept ← V(|φ⟩)] ≥ 1 − η`, where `√η ≤ ε/4`,
`Pr[|1 − p| ≥ ε : (p, ρ) ← ValEst^V(|φ⟩, ε, δ)] ≤ δ + √η`. -/
theorem corollary_4 (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (φ : Bits V.h → ℂ) (hφ : IsUnitVec φ) (η : ℝ) (hη0 : 0 ≤ η)
    (hacc : 1 - η ≤ expect V.op φ) (hηε : Real.sqrt η ≤ ε / 4) :
    veProb V ε δ (proj φ) (fun p => ε ≤ |1 - p|) ≤ δ + Real.sqrt η := by sorry

end QCatCVQC
