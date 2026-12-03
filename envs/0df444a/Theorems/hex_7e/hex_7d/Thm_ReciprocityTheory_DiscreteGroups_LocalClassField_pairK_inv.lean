-- Prove2me | Theorems.hex_7e.hex_7d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_inv
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:15.101901+00:00
-- url     : https://prove2.me/theorems/7e7d54fb-d1af-585d-989d-9c25c7e26834
-- title:
--   Local Class Field: pair K inv
-- statement:
--   The Local Class Field construction uses the pair K inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L100-L102

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_inv (a : Kˣ) (χ : charGrp (GK p K)) : pairK p K a⁻¹ χ = - pairK p K a χ := by sorry
