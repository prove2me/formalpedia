-- Prove2me | Theorems.hex_4f.hex_0a.Thm_WeilConjectures_CurveTrace_Twist_constantCompositum_curve_and_fg
-- name    : WeilConjectures.CurveTrace.Twist.constantCompositum_curve_and_fg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:05:00.555656+00:00
-- url     : https://prove2.me/theorems/4f0aef26-605e-57a3-86ef-b64ac9d16f79
-- title:
--   The constant compositum is a finitely generated function field over its constants
-- statement:
--   For a function field $F_0$ over a finite field and a finite constant extension $E$, the constant compositum $F_0E$ is a function field of one variable over $E$ (`IsCurveOver`) and is generated over $E$ by finitely many elements.
-- source:
--   Rosen, Number Theory in Function Fields, Ch. 8; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
import Definitions.hex_3b.hex_c4.Def_WeilConjectures_CurveTrace_TwistConstantCompositumCurve

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Twist
set_option autoImplicit false
open IntermediateField AlgebraicCurve KaehlerDifferential
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra k K] [Algebra k F] [Algebra F₀ F] [Algebra K F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] (E : IntermediateField k K) [Finite E]
variable [IsCurveOver k F₀] (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
include hfg
attribute [local instance] WeilConjectures.CurveTrace.Twist.constantCompositumCurveConstantsAlgebra

theorem WeilConjectures.CurveTrace.Twist.constantCompositum_curve_and_fg :
    letI := constantCompositumConstantsAlgebra (F₀ := F₀) (F := F) E
    IsCurveOver E (constantCompositum (F₀ := F₀) (F := F) E) ∧
      ∃ s : Finset (constantCompositum (F₀ := F₀) (F := F) E), adjoin E (s : Set (constantCompositum (F₀ := F₀) (F := F) E)) = ⊤ := by sorry
