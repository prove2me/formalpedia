-- Prove2me | Theorems.hex_8c.hex_2b.Thm_UpperTheory_exists_quadratic_character_of_subgroup_index_two
-- name    : UpperTheory.exists_quadratic_character_of_subgroup_index_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:01:40.693563+00:00
-- url     : https://prove2.me/theorems/8c2b5ecb-649b-57fb-a107-2d926a983115
-- title:
--   Upper Theory: exists quadratic character of subgroup index two
-- statement:
--   The Upper Theory construction uses the exists quadratic character of subgroup index two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsQuadraticCharacterOfSubgroupIndexTwo.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsQuadraticCharacterOfSubgroupIndexTwo.lean#L12-L31

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_ba.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsQuadraticCharacterOfSubgroupIndexTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.Ws UpperTheory.V.Sd.S2

theorem UpperTheory.exists_quadratic_character_of_subgroup_index_two :
    UpperTheory.V.Sd.S2.HypEx := by sorry
