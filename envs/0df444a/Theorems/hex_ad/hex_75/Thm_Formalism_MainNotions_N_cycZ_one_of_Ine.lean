-- Prove2me | Theorems.hex_ad.hex_75.Thm_Formalism_MainNotions_N_cycZ_one_of_Ine
-- name    : Formalism.MainNotions.N.cycZ_one_of_Ine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:19:23.15638+00:00
-- url     : https://prove2.me/theorems/ad75dd65-5a21-5ef1-a765-8987028fa89a
-- title:
--   N: cyc Z one of Ine
-- statement:
--   The N construction uses the cyc Z one of Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L66-L72

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.cycZ_one_of_Ine (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E))
    (hv : v ∉ placesOver D.host.E (D.nd.l i)) (g : GE D.nd)
    (hg : g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v)) :
    cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g = 1 := by sorry
