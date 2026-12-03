-- Prove2me | Theorems.hex_cb.hex_b0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairBr_add
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:17.083231+00:00
-- url     : https://prove2.me/theorems/cbb0990f-737b-5c9a-8667-e23db91a3a6a
-- title:
--   Local Class Field: pair Br add
-- statement:
--   The Local Class Field construction uses the pair Br add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L78-L80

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_add (a : Kˣ) (χ ψ : charGrp (GK p K)) :
    pairBr p K a (χ + ψ) = pairBr p K a χ + pairBr p K a ψ := by sorry
