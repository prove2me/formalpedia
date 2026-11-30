-- Prove2me | Theorems.hex_af.hex_fe.Thm_Formalism_MainNotions_N_inertia_character_mem_zpowers
-- name    : Formalism.MainNotions.N.inertia_character_mem_zpowers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:07:41.402662+00:00
-- url     : https://prove2.me/theorems/affeeae9-bc0c-4b49-ad83-f70b789bd4ba
-- title:
--   N: inertia character mem zpowers
-- statement:
--   The N construction uses the inertia character mem zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L74-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L74-L107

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

theorem Formalism.MainNotions.N.inertia_character_mem_zpowers (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E))
    (hgen : TameGen D.nd (D.nd.plOm.1 v) (D.nd.gam0 i v))
    (htame : ∀ σ ∈ wildSet D.nd (D.nd.plOm.1 v), D.nd.chi i 1 σ = 1)
    (hfin : IsOfFinOrder (D.nd.chi i 1 (D.nd.gam0 i v))) (g : GE D.nd)
    (hg : g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v)) :
    D.nd.chi i 1 g ∈ Subgroup.zpowers (D.nd.chi i 1 (D.nd.gam0 i v)) := by sorry
