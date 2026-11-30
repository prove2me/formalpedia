-- Prove2me | Theorems.hex_86.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_eq_rpow_vK_of_pos
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.norm_eq_rpow_vK_of_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:54:53.287905+00:00
-- url     : https://prove2.me/theorems/86cd7262-873e-512f-bec3-263ea521e130
-- title:
--   Local Class Field: norm eq rpow v K of pos
-- statement:
--   The Local Class Field construction uses the norm eq rpow v K of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsC.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsC.lean#L11-L16

import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.norm_eq_rpow_vK_of_pos (he : 0 < eK p K) (x : Kˣ) :
    ‖((x : K) : PadicAlgCl p)‖ = (p : ℝ) ^ (- (vK p K x : ℝ) / eK p K) := by sorry
