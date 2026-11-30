-- Prove2me | Theorems.hex_be.hex_96.Thm_Formalism_MainNotions_LemmaBAlt_sat_of_subbasis
-- name    : Formalism.MainNotions.LemmaBAlt.sat_of_subbasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:37.524874+00:00
-- url     : https://prove2.me/theorems/be96dfa6-356c-5c73-bdb7-668a3e5cc77c
-- title:
--   Lemma BAlt: sat of subbasis
-- statement:
--   The Lemma BAlt construction uses the sat of subbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L215-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L215-L230

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.sat_of_subbasis {O M ι : Type*} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] (v : ι → M)
    (hv : LinearIndependent O v) (s : Set ι) (f : M) (a : O) (ha : a ≠ 0)
    (hf : f ∈ Submodule.span O (Set.range v)) (haf : a • f ∈ Submodule.span O (v '' s)) :
    f ∈ Submodule.span O (v '' s) := by sorry
