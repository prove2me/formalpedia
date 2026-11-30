-- Prove2me | Theorems.hex_6f.hex_7d.Thm_GlobalTheory_NormSum_Expand_approx_La
-- name    : GlobalTheory.NormSum.Expand.approx_La
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:03:43.460051+00:00
-- url     : https://prove2.me/theorems/6f7dacf2-d3e4-5889-9bea-300ca1c253d5
-- title:
--   Expand: approx La
-- statement:
--   The Expand construction uses the approx La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L275-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L275-L301

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}

theorem GlobalTheory.NormSum.Expand.approx_La (hψ : GL3Theta.InducedCMType D) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
    (g : GL (Fin N) (AE D)) (g' : GL (Fin N') (AE D)) {L L'}
    (hL : Moves D g L) (hL' : Moves D g' L') {x : VC D N N'} (hx : x ∈ La0 D (tor0 D cc δ) N N') :
    ∃ B, x = pt D (tor0 D cc δ) δ B ∧ ∀ M : ℕ, 0 < M →
      ∃ B', pt D (tor0 D cc δ) δ B' ∈ La D (tor0 D cc δ) L L' ∧ CloseTo D cc M g g' B B' := by sorry
