-- Prove2me | Theorems.hex_95.hex_aa.Thm_WeilConjectures_CurveTrace_Balanced_hsTrace_tensorEnd
-- name    : WeilConjectures.CurveTrace.Balanced.hsTrace_tensorEnd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:52:07.62691+00:00
-- url     : https://prove2.me/theorems/95aa2feb-f250-5eca-9530-73cb2a58b8a3
-- title:
--   The trace of $f\otimes\mathrm{id}_N$ on a balanced tensor product $M\otimes_AN$ is the image of the Hattori–Stallings trace of $f$ under the trace character of $N$
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (a ring, not necessarily commutative), $N$ an $A$-module, with compatible $k$-module structure, that is finite and projective over $k$, and $M$ a right $A$-module (a module over $A^{\mathrm{op}}$), with compatible $k$-module structure, that is finite and projective over $A^{\mathrm{op}}$. Let $f$ be an $A^{\mathrm{op}}$-linear endomorphism of $M$.
--
--   Then the trace over $k$ of the endomorphism `tensorEnd f` of $M\otimes_AN$ induced by $f$ (the Hattori–Stallings trace `hsTrace`, read in $k$ through `traceQuotAddEquiv`) equals the image of the Hattori–Stallings trace of $f$, an element of $A^{\mathrm{op}}/[A^{\mathrm{op}},A^{\mathrm{op}}]$, under the character `coefficientCharacter k A N`. The $k$-module $M\otimes_AN$ is finite and projective by `finite_tensor` and `projective_tensor`.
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
import Definitions.hex_df.hex_7f.Def_WeilConjectures_CurveTrace_PerfectBalancedTrace
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

open WeilConjectures.CurveTrace.Balanced
variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]
variable {k A N}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]
  [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]

theorem WeilConjectures.CurveTrace.Balanced.hsTrace_tensorEnd (f : M →ₗ[Aᵐᵒᵖ] M) :
    letI := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
    letI := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.tensorEnd (k := k) (N := N) f)) =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.hsTrace f) := by sorry
