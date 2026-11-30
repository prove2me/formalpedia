-- Prove2me | Theorems.hex_99.hex_58.Thm_GlobalTheory_FlagMeas_ConstBd_inv_sph_le
-- name    : GlobalTheory.FlagMeas.ConstBd.inv_sph_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:04.403059+00:00
-- url     : https://prove2.me/theorems/995882e5-3906-58eb-afe4-bc56daf41a75
-- title:
--   Const Bd: inv sph le
-- statement:
--   The Const Bd construction uses the inv sph le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagExplicitConstantLeExpNegHalf.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagExplicitConstantLeExpNegHalf.lean#L38-L53

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NegLogProdLValEtaLeAndPosStatement
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPowStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogUnitarySphereVolumeProductRatioLeLargeRankStatement
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySphereVolumeProductRatioAndInvBoundsStatement
import Definitions.hex_d8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPowStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas
open GlobalTheory.FlagMeas.ConstBd

theorem GlobalTheory.FlagMeas.ConstBd.inv_sph_le (J : ℕ) (s : ℝ) (hJ : (J : ℝ) ≤ s) (hJ1 : 1 ≤ J) :
    (sphV J)⁻¹ ≤ Real.exp (J * (s / 2 * Real.log s)) := by sorry
