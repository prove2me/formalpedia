-- Prove2me | Theorems.hex_a5.hex_26.Thm_P2M_GlobalTheory_JSW_MirCinf_SmoothGrowth_htInf_pos__6a3d656ca811
-- name    : P2M_GlobalTheory_JSW_MirCinf_SmoothGrowth_htInf_pos__6a3d656ca811
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:36.985384+00:00
-- url     : https://prove2.me/theorems/a52693dc-4547-596b-a502-c43bc2e16516
-- title:
--   P2 M Global Theory JSW Mir Cinf Smooth Growth ht Inf pos  6a3d656ca811: P2 M Global Theory JSW Mir Cinf Smooth Growth ht Inf pos  6a3d656ca811
-- statement:
--   The P2 M Global Theory JSW Mir Cinf Smooth Growth ht Inf pos  6a3d656ca811 construction uses the P2 M Global Theory JSW Mir Cinf Smooth Growth ht Inf pos  6a3d656ca811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L50-L52

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.JSW.MirCinf.SmoothGrowth

theorem P2M_GlobalTheory_JSW_MirCinf_SmoothGrowth_htInf_pos__6a3d656ca811 (g : GL (Fin n) (Cinf E)) : 0 < htInf g := by sorry

alias «GlobalTheory».«JSW».«MirCinf».«SmoothGrowth».«htInf_pos'» := P2M_GlobalTheory_JSW_MirCinf_SmoothGrowth_htInf_pos__6a3d656ca811
