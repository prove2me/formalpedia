-- Prove2me | Theorems.hex_5b.hex_16.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_support_subset
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_support_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:17:01.282632+00:00
-- url     : https://prove2.me/theorems/5b165e3c-3458-4fdd-980b-0fd673e7c700
-- title:
--   Standard Monomial Space: supp Proj support subset
-- statement:
--   The Standard Monomial Space construction uses the supp Proj support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L433-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L433-L441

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_support_subset (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (A : MvPolynomial σ R) :
    (suppProj R s A).support ⊆ A.support := by sorry
