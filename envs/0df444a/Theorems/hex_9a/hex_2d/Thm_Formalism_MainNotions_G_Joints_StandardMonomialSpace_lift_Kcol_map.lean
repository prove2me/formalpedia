-- Prove2me | Theorems.hex_9a.hex_2d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_Kcol_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_Kcol_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:50:08.45594+00:00
-- url     : https://prove2.me/theorems/9a2d3409-b3f4-4eb1-96f1-47b3bdaaa26c
-- title:
--   Standard Monomial Space: lift Kcol map
-- statement:
--   The Standard Monomial Space construction uses the lift Kcol map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1693-L1706
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1693-L1706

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_Kcol_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N n : ℕ}
    (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) :
    ∀ J : Finset (Fin n), MvPolynomial.map f (Kcol R mu c j J) = Kcol R' mu c j J := by sorry
