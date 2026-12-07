-- Prove2me | Theorems.hex_62.hex_07.Thm_WeilConjectures_CurveTrace_ActionCurveModel_exists_homotopy_model
-- name    : WeilConjectures.CurveTrace.ActionCurveModel.exists_homotopy_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:30:10.834609+00:00
-- url     : https://prove2.me/theorems/620716a9-39e8-5d86-a6ee-d9d78504ac1c
-- title:
--   A homotopy-equivalent perfect model of the group complex
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed; let $G$ be a finite group acting on a constructible torsion sheaf $A$ on $X_{ét}$, killed by $n\ne0$ with $n$ invertible in $k$, such that at every point of $X$ the stalk of $A$ is an injective $\mathbb Z/n[G]$-module. There is a complex $P$ of finite projective $\mathbb Z/n[G]$-modules, zero outside degrees $0,1,2$, homotopy equivalent to the group complex of $A$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.ActionCurveModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Group G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) [NeZero n] (hA : n • 𝟙 A.V = 0)
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hc : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)
include c hi hc hn

theorem WeilConjectures.CurveTrace.ActionCurveModel.exists_homotopy_model :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ),
      Nonempty (HomotopyEquiv P (complex A n hA)) ∧
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by sorry
