-- Prove2me | Theorems.hex_4a.hex_63.Thm_Formalism_MainNotions_SelectionLemmas_Pf_discriminant_nonzero_of_injective_tops
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.discriminant_nonzero_of_injective_tops
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:44:05.400135+00:00
-- url     : https://prove2.me/theorems/4a63fbba-9d92-5f79-ab79-074815fb23e3
-- title:
--   Pf: discriminant nonzero of injective tops
-- statement:
--   The Pf construction uses the discriminant nonzero of injective tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroOfInjectiveTops.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroOfInjectiveTops.lean#L51-L63

import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Definitions.hex_af.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroOfInjectiveTops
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.discriminant_nonzero_of_injective_tops (hInj : LateVectorsDistinctLeadingTerms) : DiscriminantNonzeroModUniformiser := by sorry
