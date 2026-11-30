-- Prove2me | Theorems.hex_d8.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_mul
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:38:07.971983+00:00
-- url     : https://prove2.me/theorems/d8fceb68-ade9-4f77-bbf2-80550424f7a3
-- title:
--   Standard Monomial Space: hom Pol mul
-- statement:
--   The Standard Monomial Space construction uses the hom Pol mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L515-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L515-L524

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_mul (R : Type) [CommRing R] {ι : Type} {n : ℕ} {d d' : ι → ℕ} {P Q : MvPolynomial (ι × Fin n) R}
    (hP : P ∈ Pol R n d) (hQ : Q ∈ Pol R n d') : P * Q ∈ Pol R n (d + d') := by sorry
