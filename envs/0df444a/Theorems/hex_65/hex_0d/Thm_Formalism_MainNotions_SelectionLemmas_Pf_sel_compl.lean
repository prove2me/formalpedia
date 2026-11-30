-- Prove2me | Theorems.hex_65.hex_0d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_compl
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sel_compl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:41.792746+00:00
-- url     : https://prove2.me/theorems/650d205b-5535-525b-b405-a55edf8e8fa5
-- title:
--   Pf: sel compl
-- statement:
--   The Pf construction uses the sel compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L12-L15

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.SelectionLemmas.Pf.sel_compl {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    (N N' S : Submodule R M) (hNN' : IsCompl N N') [Module.Finite R N] (hS : S ≤ N)
    (hsat : ∀ (a : R) (x : M), a ≠ 0 → a • x ∈ S → x ∈ S) : ∃ T : Submodule R M, IsCompl S T := by sorry
