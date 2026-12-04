-- Prove2me | Theorems.hex_da.hex_31.Thm_OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample
-- name    : OAI.PiExponent.ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:30.11296+00:00
-- url     : https://prove2.me/theorems/da316fc6-de61-58ca-afae-cf5b74ab7c4a
-- title:
--   Finite Krull dimension from properness and ampleness
-- statement:
--   A scheme proper over the complex numbers and equipped with an ample line bundle has topological Krull dimension bounded by a natural number.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/ProperAmpleFiniteDimension.lean#L48-L62

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section
namespace PiExponent.ProperAmpleFiniteDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective

section Graded
variable {A S : Type*} [CommRing A] [SetLike S A] [AddSubmonoidClass S A]
    (G : ℕ → S) [GradedRing G]

end Graded

theorem exists_dimension_bound_of_proper_ample {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) :
    ∃ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by sorry

end PiExponent.ProperAmpleFiniteDimension

end

end OAI
