-- Prove2me | Theorems.hex_87.hex_5d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_thr_top
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_thr_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:42:51.848127+00:00
-- url     : https://prove2.me/theorems/875def5e-445b-5c4d-8062-6d678291a8ab
-- title:
--   Standard Monomial Space: exists thr top
-- statement:
--   The Standard Monomial Space construction uses the exists thr top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L797-L803
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L797-L803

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
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_thr_top (v : WithTop ℤ) (Bv : Finset ℤ) :
    ∃ t : ℤ, (t : WithTop ℤ) ≤ v ∧ ∀ X ∈ Bv, (X : WithTop ℤ) ≤ v → X ≤ t := by sorry
