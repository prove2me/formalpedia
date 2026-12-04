-- Prove2me | Theorems.hex_86.hex_f4.Thm_GlobalTheory_TorsionJets_deriv_translate_mem
-- name    : GlobalTheory.TorsionJets.deriv_translate_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:11:51.904288+00:00
-- url     : https://prove2.me/theorems/86f4a7a7-c09b-5fd0-99c7-d4a6b76f04fb
-- title:
--   Torsion Jets: deriv translate mem
-- statement:
--   The Torsion Jets construction uses the deriv translate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateThetaJetsDenominatorBound.lean#L94-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionTranslateThetaJetsDenominatorBound.lean#L94-L129

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Definitions.hex_9c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicWeierstrassModelAbscissaTwoTorsionLeOne
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_7c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBound
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0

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
open GlobalTheory GlobalTheory.TorsionJets
open PowerSeries GlobalTheory.ThetaParam
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorsionJets.deriv_translate_mem (D : D7) (hI : Inp D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
    (hCrv : Crv D cc δ) (t0 : ℂ) (hT : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (y : ℂ) (N : ℕ) (hN : 0 < N)
    (hy : (N : ℂ) * y ∈ lamOf D cc δ) (n : ℕ) :
    iteratedDeriv n (U1 (lamOf D cc δ) y (GL3Theta.th0 (lamOf D cc δ) t0)) 0 ∈ Qbar := by sorry
