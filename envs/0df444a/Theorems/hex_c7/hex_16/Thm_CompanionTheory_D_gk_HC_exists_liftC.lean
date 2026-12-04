-- Prove2me | Theorems.hex_c7.hex_16.Thm_CompanionTheory_D_gk_HC_exists_liftC
-- name    : CompanionTheory.D.gk.HC.exists_liftC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:53.553727+00:00
-- url     : https://prove2.me/theorems/c7169e7a-d4ab-5c9e-b1a2-ca3a8af7aa69
-- title:
--   HC: exists lift C
-- statement:
--   The HC construction uses the exists lift C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L91-L109

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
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

theorem CompanionTheory.D.gk.HC.exists_liftC {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hg : g ∈ Formalism.MainNotions.S.UJset (epq p q))
    (w : ℂˣ) (hw : (w : ℂ) ^ 2 = g.det) : ∃ x : T.G, rx (covC T x) = g ∧ T.sq x = w := by sorry
