-- Prove2me | Theorems.hex_b4.hex_8b.Thm_PI_UnitaryGroupMassFormula_PhSchurConv_Main_coef_conv
-- name    : PI.UnitaryGroupMassFormula.PhSchurConv.Main.coef_conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:39:55.790847+00:00
-- url     : https://prove2.me/theorems/b48b7b0f-75ef-470a-84c8-e584847e3f64
-- title:
--   Main: coef conv
-- statement:
--   The Main construction uses the coef conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SchurConvolution/MapMulApply.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SchurConvolution/MapMulApply.lean#L36-L46

import Mathlib
import Definitions.hex_88.hex_46.Def_Formalism_PeriodIntegrals_PhSchurConv
import Definitions.hex_ab.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurConvolution_MapMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhSchurConv PI.UnitaryGroupMassFormula.PhSchurConv.Main
open PI.PhSchurConv

theorem PI.UnitaryGroupMassFormula.PhSchurConv.Main.coef_conv {G : Type} [Group G] [TopologicalSpace G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : G → (H →L[ℂ] H)} (hU : IsURep σ) (g x y : G) (w : H) :
    ⟪w, σ (x⁻¹ * g⁻¹ * y) w⟫_ℂ = ⟪σ g (σ x w), σ y w⟫_ℂ := by sorry
