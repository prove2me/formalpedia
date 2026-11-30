-- Prove2me | Theorems.hex_a4.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_det
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistSub_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:46:34.346129+00:00
-- url     : https://prove2.me/theorems/a42891a8-d4fa-5ecd-a3a5-f1434b9d3fa1
-- title:
--   Standard Monomial Space: twist Sub det
-- statement:
--   The Standard Monomial Space construction uses the twist Sub det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L276-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L276-L288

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistSub_det {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n) (y : Fin n → ι)
    (hy : ∀ i, y i ∈ S ∧ LL.vec (y i) = true) :
    twistSub LL S j (Matrix.det (Matrix.of fun a b : Fin n => (X (y a, b) : MvPolynomial (ι × Fin n) R))) =
      MvPolynomial.map (coefL R n) (Matrix.det (Matrix.of fun a b : Fin n => (X (y a, b) : MvPolynomial (ι × Fin n) R)))
        * C (LaurentPolynomial.T 1) := by sorry
