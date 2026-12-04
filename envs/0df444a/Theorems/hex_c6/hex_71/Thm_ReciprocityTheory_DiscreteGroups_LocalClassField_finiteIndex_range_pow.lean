-- Prove2me | Theorems.hex_c6.hex_71.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_range_pow
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.finiteIndex_range_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:07.688716+00:00
-- url     : https://prove2.me/theorems/c671f8cf-8a85-5eba-84b9-dcca36ca9fe5
-- title:
--   Local Class Field: finite Index range pow
-- statement:
--   The Local Class Field construction uses the finite Index range pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpen.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpen.lean#L40-L41

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_81.hex_60.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenA
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.finiteIndex_range_pow (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) :
    (powMonoidHom n : Kˣ →* Kˣ).range.FiniteIndex := by sorry
