-- Prove2me | Theorems.hex_92.hex_c4.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective__38de3a2138b5
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective__38de3a2138b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:46:53.443938+00:00
-- url     : https://prove2.me/theorems/92c40752-9cc3-5afd-bb55-7fd45e5072e0
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field of K injective  38de3a2138b5: P2 M Reciprocity Theory Discrete Groups Local Class Field of K injective  38de3a2138b5
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field of K injective  38de3a2138b5 construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field of K injective  38de3a2138b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/Existence.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/Existence.lean#L60-L64

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_11.hex_e4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Kummer
import Definitions.hex_15.hex_47.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BaseCase
import Definitions.hex_f2.hex_f6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceA
import Definitions.hex_79.hex_39.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceB
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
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

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective__38de3a2138b5 : Injective (ofK p K) := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«ofK_injective'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_ofK_injective__38de3a2138b5
