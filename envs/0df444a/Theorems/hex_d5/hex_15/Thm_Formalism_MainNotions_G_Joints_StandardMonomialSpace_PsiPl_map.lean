-- Prove2me | Theorems.hex_d5.hex_15.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_PsiPl_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.PsiPl_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:49.354414+00:00
-- url     : https://prove2.me/theorems/d5156a58-07e8-55f9-aa2b-a898563edb7f
-- title:
--   Standard Monomial Space: Psi Pl map
-- statement:
--   The Standard Monomial Space construction uses the Psi Pl map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1715-L1719
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1715-L1719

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.PsiPl_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N r K : ℕ}
    (nu : Fin (N + 1) → Fin r → ℤ) (I : ℤ → Finset (Fin r)) :
    MvPolynomial.map f (PsiPl (K := K) R nu I) = PsiPl (K := K) R' nu I := by sorry
