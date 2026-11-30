-- Prove2me | Theorems.hex_81.hex_43.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_disjoint
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_of_disjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:51:35.373172+00:00
-- url     : https://prove2.me/theorems/8143a9b7-f243-49a4-9a88-db1ba14fea8a
-- title:
--   Standard Monomial Space: supp Proj of disjoint
-- statement:
--   The Standard Monomial Space construction uses the supp Proj of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L464-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L464-L474

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_of_disjoint (R : Type) [CommRing R] {σ : Type} (s t : Set (σ →₀ ℕ)) (A : MvPolynomial σ R)
    (hA : A ∈ restrictSupport R t) (hst : Disjoint s t) : suppProj R s A = 0 := by sorry
