-- Prove2me | Theorems.hex_8c.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_eq_mul_of_le
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.eK_eq_mul_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:58.439681+00:00
-- url     : https://prove2.me/theorems/8c443b17-269b-5f13-bef5-0e0c332e5150
-- title:
--   Local Class Field: e K eq mul of le
-- statement:
--   The Local Class Field construction uses the e K eq mul of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsC.lean#L88-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsC.lean#L88-L88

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
variable {K L}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.eK_eq_mul_of_le (h : K ≤ L) : eK p L = eLK p K L * eK p K := by sorry
