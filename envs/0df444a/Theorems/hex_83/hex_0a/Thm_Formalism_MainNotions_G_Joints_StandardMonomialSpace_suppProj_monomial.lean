-- Prove2me | Theorems.hex_83.hex_0a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_monomial
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:06.048922+00:00
-- url     : https://prove2.me/theorems/830a8f9a-f41c-5b18-b1c6-9c92324f179e
-- title:
--   Standard Monomial Space: supp Proj monomial
-- statement:
--   The Standard Monomial Space construction uses the supp Proj monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L403-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L403-L410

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
open Classical

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.suppProj_monomial (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (m : σ →₀ ℕ) (a : R) :
    suppProj R s (monomial m a) = if m ∈ s then monomial m a else 0 := by sorry
