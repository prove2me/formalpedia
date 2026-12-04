-- Prove2me | Theorems.hex_cf.hex_26.Thm_GlobalTheory_JSW_MirCinf_isModGrowthInf_smoothMatInf
-- name    : GlobalTheory.JSW.MirCinf.isModGrowthInf_smoothMatInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:55:35.108507+00:00
-- url     : https://prove2.me/theorems/cf266c5e-478c-579c-b735-163998bc7842
-- title:
--   Mir Cinf: is Mod Growth Inf smooth Mat Inf
-- statement:
--   The Mir Cinf construction uses the is Mod Growth Inf smooth Mat Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L97-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L97-L154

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
open SmoothGrowth

theorem GlobalTheory.JSW.MirCinf.isModGrowthInf_smoothMatInf : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (α : (Fin n → Fin n → Cinf E) → ℂ),
    Continuous α → HasCompactSupport α → tsupport α ⊆ {x | IsUnit (Matrix.of x)} →
    ∀ W : GL (Fin n) (Cinf E) → ℂ, IsModGrowthInf W → IsModGrowthInf (smoothMatInf α W) := by sorry
