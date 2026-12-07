-- Prove2me | Theorems.hex_9f.hex_1e.Thm_WeilConjectures_CurveTrace_Balanced_hsTrace_weightedTensorEnd
-- name    : WeilConjectures.CurveTrace.Balanced.hsTrace_weightedTensorEnd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:52:07.505743+00:00
-- url     : https://prove2.me/theorems/9f1eefda-e4ad-5f99-9d34-afd4716f16f5
-- title:
--   The trace of $f\otimes t$ on a balanced tensor product $M\otimes_AN$ is the image of the Hattori–Stallings trace of $f$ under the trace character of $N$ weighted by $t$
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (a ring, not necessarily commutative), $N$ an $A$-module, with compatible $k$-module structure, that is finite and projective over $k$, and $M$ a right $A$-module (a module over $A^{\mathrm{op}}$), with compatible $k$-module structure, that is finite and projective over $A^{\mathrm{op}}$. Let $f$ be an $A^{\mathrm{op}}$-linear endomorphism of $M$ and $t$ an $A$-linear endomorphism of $N$.
--
--   Then the trace over $k$ of the endomorphism `weightedTensorEnd k A N f t` of $M\otimes_AN$ induced by $f\otimes t$ (the Hattori–Stallings trace `hsTrace`, read in $k$ through `traceQuotAddEquiv`) equals the image of the Hattori–Stallings trace of $f$ under the character `weightedCoefficientCharacter k A N t`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
import Definitions.hex_b8.hex_a7.Def_WeilConjectures_CurveTrace_PerfectWeightedTensorTrace
set_option autoImplicit false

open WeilConjectures.CurveTrace.Balanced
variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]
  {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]
variable [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]

theorem WeilConjectures.CurveTrace.Balanced.hsTrace_weightedTensorEnd (f : M →ₗ[Aᵐᵒᵖ] M) (t : N →ₗ[A] N) :
    letI := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
    letI := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.weightedTensorEnd k A N f t)) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A N t (WeilConjectures.CurveTrace.hsTrace f) := by sorry
