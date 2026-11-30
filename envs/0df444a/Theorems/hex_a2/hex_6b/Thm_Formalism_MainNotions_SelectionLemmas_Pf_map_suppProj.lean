-- Prove2me | Theorems.hex_a2.hex_6b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_map_suppProj
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.map_suppProj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:44:12.030974+00:00
-- url     : https://prove2.me/theorems/a26b9e1f-72eb-5efd-8d73-dcaaed56b53d
-- title:
--   Pf: map supp Proj
-- statement:
--   The Pf construction uses the map supp Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L21-L26

import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
import Definitions.hex_36.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentReductionOfColumnWords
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.map_suppProj {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type} (s : Set (σ →₀ ℕ))
    (A : MvPolynomial σ R) : MvPolynomial.map f (suppProj R s A) = suppProj S s (MvPolynomial.map f A) := by sorry
