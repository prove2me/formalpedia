-- Prove2me | Theorems.hex_9e.hex_5f.Thm_WeilConjectures_Duality_exists_proper_trace_duality
-- name    : WeilConjectures.Duality.exists_proper_trace_duality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T12:09:46.069959+00:00
-- url     : https://prove2.me/theorems/9e5f9564-2625-5921-b216-31600988e9b1
-- title:
--   Trace duality for a smooth proper variety
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. Let $K$ be algebraically closed with $\ell\neq0$ in $K$ and $g:X\to\operatorname{Spec}K$ proper, locally projective and smooth of relative dimension $d$. There is $\operatorname{Tr}:H^{2d}(X,Q_X)\to Q$ such that for every finite locally constant sheaf $F$ killed by a power of $\ell$ and $r+s=2d$, the cup product pairing $\operatorname{Ext}^s(F,Q_X)\to\operatorname{Hom}(H^r(X,F),Q)$, $y\mapsto\operatorname{Tr}\circ(\cdot\cup y)$, is bijective.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, Theorem 1.13 (Poincaré duality), p. 144 (PDF p. 160). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Duality.exists_proper_trace_duality
    (ell : ℕ) [hPrime : Fact ell.Prime]
    {K : Type} [hFieldK : Field K] [hAlgClosedK : IsAlgClosed K]
    (hEll : (ell : K) ≠ 0)
    {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [hProper : IsProper g]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [hSmooth : SmoothOfRelativeDimension d g] :
    ∃ Tr : SmallEtaleCohomology X (qSh ell X) (2 * d) →+ QlZl ell,
      ∀ F : SmallEtaleAbelianSheaf X, IsFiniteLocallyConstant F →
        (∃ N : ℕ, (ell ^ N) • 𝟙 F = 0) → ProperTraceDuality ell d Tr F := by sorry
