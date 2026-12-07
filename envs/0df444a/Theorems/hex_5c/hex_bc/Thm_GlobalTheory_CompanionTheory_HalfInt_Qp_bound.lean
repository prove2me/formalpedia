-- Prove2me | Theorems.hex_5c.hex_bc.Thm_GlobalTheory_CompanionTheory_HalfInt_Qp_bound
-- name    : GlobalTheory.CompanionTheory.HalfInt.Qp_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:34.142573+00:00
-- url     : https://prove2.me/theorems/5cbc0dd8-e0e3-5e6b-8352-0e99f544a9de
-- title:
--   Half Int: Qp bound
-- statement:
--   The Half Int construction uses the Qp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L284-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L284-L317

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}

theorem GlobalTheory.CompanionTheory.HalfInt.Qp_bound (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : s ∈ HP (1 / 4)) :
    ‖Qp c n p s‖ ≤ K0 * (p : ℝ) ^ n.natAbs.factorization p := by sorry
