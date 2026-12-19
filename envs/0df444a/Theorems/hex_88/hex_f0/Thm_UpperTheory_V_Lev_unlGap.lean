-- Prove2me | Theorems.hex_88.hex_f0.Thm_UpperTheory_V_Lev_unlGap
-- name    : UpperTheory.V.Lev.unlGap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:14:16.912639+00:00
-- url     : https://prove2.me/theorems/88f09fac-5221-57a3-a26c-1ce2336c2b30
-- title:
--   Lev: unl Gap
-- statement:
--   The Lev construction uses the unl Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/UnlGap.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/UnlGap.lean#L8-L29

import Definitions.hex_d5.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CountRankThree
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_c4.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisRepValuesInFiniteExtension
import Definitions.hex_2f.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_CycIne
import Definitions.hex_db.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_UnlGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Lev.unlGap :
    UpperTheory.V.Lev.UnlGap := by sorry
