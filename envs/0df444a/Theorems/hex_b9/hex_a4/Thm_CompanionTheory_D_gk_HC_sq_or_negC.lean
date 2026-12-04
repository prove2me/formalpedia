-- Prove2me | Theorems.hex_b9.hex_a4.Thm_CompanionTheory_D_gk_HC_sq_or_negC
-- name    : CompanionTheory.D.gk.HC.sq_or_negC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:45:53.464429+00:00
-- url     : https://prove2.me/theorems/b9a4978d-34fe-5bb0-9d78-5de5283f2078
-- title:
--   HC: sq or neg C
-- statement:
--   The HC construction uses the sq or neg C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L130-L135

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_VecRel_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ} (T : GrpData p q)

theorem CompanionTheory.D.gk.HC.sq_or_negC {x y : T.G} (h : T.cov x = T.cov y) : T.sq x = T.sq y ∨ T.sq x = -T.sq y := by sorry
