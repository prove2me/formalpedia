-- Prove2me | Theorems.hex_cc.hex_53.Thm_CompanionTheory_D_gk_HC_sigC_eq
-- name    : CompanionTheory.D.gk.HC.sigC_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:40:35.035797+00:00
-- url     : https://prove2.me/theorems/cc53f7eb-c691-5a29-a4b5-6fe527cceae6
-- title:
--   HC: sig C eq
-- statement:
--   The HC construction uses the sig C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L163-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L163-L181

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
variable {p q : ℕ} {T : GrpData p q} (πU : URep T)

theorem CompanionTheory.D.gk.HC.sigC_eq {j : ℕ} {z : T.G} (hz : T.cov z = 1 ∧ T.sq z = -1) (hP : πU.π z = ((-1 : ℂ) ^ j) • 1)
    (x : T.G) : sigC πU j (rx (covC T x)) = ((((T.sq x : ℂˣ) : ℂ))⁻¹ ^ j) • πU.π x := by sorry
