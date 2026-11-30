-- Prove2me | Theorems.hex_6d.hex_90.Thm_GlobalTheory_WpForm_exists_subst_inverse
-- name    : GlobalTheory.WpForm.exists_subst_inverse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:51.135249+00:00
-- url     : https://prove2.me/theorems/6d9093b8-84cd-5504-90d2-045172dcf5dc
-- title:
--   Wp Form: exists subst inverse
-- statement:
--   The Wp Form construction uses the exists subst inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeierstrassPFormalGroupLogUniformises.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeierstrassPFormalGroupLogUniformises.lean#L17-L26

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_a6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsWeierstrassPSeries
import Definitions.hex_7b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeierstrassPFormalGroupLogUniformises
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.WpForm
open PowerSeries

theorem GlobalTheory.WpForm.exists_subst_inverse {R : Type*} [CommRing R] (l : PowerSeries R)
    (h0 : constantCoeff l = 0) (h1 : coeff 1 l = 1) :
    ∃ ex : PowerSeries R, constantCoeff ex = 0 ∧
      subst ex l = (X : PowerSeries R) ∧ subst l ex = (X : PowerSeries R) := by sorry
