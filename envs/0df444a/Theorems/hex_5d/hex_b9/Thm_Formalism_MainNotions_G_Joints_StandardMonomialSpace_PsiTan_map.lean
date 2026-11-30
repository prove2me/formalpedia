-- Prove2me | Theorems.hex_5d.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_PsiTan_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.PsiTan_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:46.597944+00:00
-- url     : https://prove2.me/theorems/5db90e06-460b-58e2-a3f9-d8d662c1d4f5
-- title:
--   Standard Monomial Space: Psi Tan map
-- statement:
--   The Standard Monomial Space construction uses the Psi Tan map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1721-L1725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1721-L1725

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.PsiTan_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N r K : ℕ}
    (ka : Fin (N + 1) → Fin K → ℤ) (I : ℤ → Finset (Fin K)) :
    MvPolynomial.map f (PsiTan (r := r) R ka I) = PsiTan (r := r) R' ka I := by sorry
