-- Prove2me | Theorems.hex_6c.hex_ee.Thm_WeilConjectures_Etale_RfShriek_vanishing_proj
-- name    : WeilConjectures.Etale.RfShriek.vanishing_proj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:05.833667+00:00
-- url     : https://prove2.me/theorems/6ceeabef-233e-5bb4-a2ea-0d37cac5472a
-- title:
--   Vanishing of $R^q\bar f_*j_!F$ above twice the fibre dimension
-- statement:
--   Let $j:U\to P$ be an open immersion and $\bar f:P\to S$ proper, $S$ locally noetherian, $\bar f$ locally projective over a perfect field $K$, $d$ a bound for the dimensions of the fibres of $\bar f\circ j$, and $\ell$ invertible on $S$ (universe $0$). For every abelian sheaf $F$ on $U_{ét}$ killed by a power of $\ell$ and every $q>2d$, $R^q\bar f_*(j_!F)=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Additivity
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.vanishing_proj {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
    [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q) :
    IsZero ((higherDirectImage fbar q).obj ((shriek j).obj F)) := by sorry
