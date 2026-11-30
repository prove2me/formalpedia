-- Prove2me | Theorems.hex_4b.hex_47.Thm_Formalism_MainNotions_SumRepresentations_good_part_image_iff
-- name    : Formalism.MainNotions.SumRepresentations.good_part_image_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:45:27.553851+00:00
-- url     : https://prove2.me/theorems/4b478118-06c7-50f6-a422-d3e358b9faa8
-- title:
--   Sum Representations: good part image iff
-- statement:
--   The Sum Representations construction uses the good part image iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1576-L1590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1576-L1590

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.good_part_image_iff (i : N.Loc) (hInt : Rows.IsotInternal what₂) (h42 : At.Conclusion42 N A i)
    (h1 : ∀ x ∈ ZgoodN N A i, ∀ Sig, HasParamX N A i x Sig →
      (MjSig N A i Sig).map (what₂.thetaT (N.mu i) (N.j i)) = eigC N A i x) :
    (goodPartM N A i).map (what₂.thetaT (N.mu i) (N.j i)) = ⨆ x ∈ ZgoodN N A i, eigC N A i x ↔
      goodPartM N A i = ⨆ x ∈ ZgoodN N A i, ⨆ Sig ∈ {Sig | HasParamX N A i x Sig}, MjSig N A i Sig := by sorry
