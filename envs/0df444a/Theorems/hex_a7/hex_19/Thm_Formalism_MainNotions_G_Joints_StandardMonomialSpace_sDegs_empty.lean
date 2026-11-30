-- Prove2me | Theorems.hex_a7.hex_19.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_empty
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_empty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:06.418298+00:00
-- url     : https://prove2.me/theorems/a7193542-d6e0-5248-a30f-62033f1f0332
-- title:
--   Standard Monomial Space: s Degs empty
-- statement:
--   The Standard Monomial Space construction uses the s Degs empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L770-L787
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L770-L787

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
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_empty [IsDomain R] {ι : Type} {n : ℕ} (LL : Letters ι) (j : Fin n) (A : MvPolynomial (ι × Fin n) R)
    (hA : A ≠ 0) : sDegs LL ∅ j A = {0} := by sorry
