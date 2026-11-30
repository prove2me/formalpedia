-- Prove2me | Theorems.hex_59.hex_32.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_mem
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:14:09.267056+00:00
-- url     : https://prove2.me/theorems/5932e2b5-0deb-4256-92e8-f277a87ea1a5
-- title:
--   Standard Monomial Space: pol Comp of mem
-- statement:
--   The Standard Monomial Space construction uses the pol Comp of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L492-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L492-L494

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_mem (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R)
    (hA : A ∈ Pol R n d) : polComp R n d A = A := by sorry
