-- Prove2me | Theorems.hex_4e.hex_66.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_exists_sum
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_exists_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:13.996945+00:00
-- url     : https://prove2.me/theorems/4e66de3f-e11d-4eaf-b598-565027cfb8ab
-- title:
--   Standard Monomial Space: proj exists sum
-- statement:
--   The Standard Monomial Space construction uses the proj exists sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2259-L2283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2259-L2283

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_exists_sum (R : Type) [CommRing R] {N r K : ℕ} (A : MvPolynomial (Fin N × Fin (r + K)) R) :
    ∃ T : Finset ((Fin N → ℕ) × (Fin N → ℕ)), A = ∑ d ∈ T, suppProj R (biSet d.1 d.2) A := by sorry
