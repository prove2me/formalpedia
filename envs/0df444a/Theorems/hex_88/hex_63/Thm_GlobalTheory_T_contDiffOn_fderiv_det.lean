-- Prove2me | Theorems.hex_88.hex_63.Thm_GlobalTheory_T_contDiffOn_fderiv_det
-- name    : GlobalTheory.T.contDiffOn_fderiv_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:15:00.06963+00:00
-- url     : https://prove2.me/theorems/88636fe9-a1f7-5ed2-9726-8787e2de9f94
-- title:
--   T: cont Diff On fderiv det
-- statement:
--   The T construction uses the cont Diff On fderiv det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFderivDet
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFderivDetStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contDiffOn_fderiv_det : ∀ (d : ℕ) (N : Set ((Fin d → ℂ) × (Fin d → ℂ))) (G : (Fin d → ℂ) × (Fin d → ℂ) → Fin d → ℂ), IsOpen N → ContDiffOn ℝ ∞ G N → ContDiffOn ℝ ∞ (fun p : (Fin d → ℂ) × (Fin d → ℂ) => (fderiv ℝ (fun ξ => G (p.1, ξ)) p.2).det) N := by sorry
