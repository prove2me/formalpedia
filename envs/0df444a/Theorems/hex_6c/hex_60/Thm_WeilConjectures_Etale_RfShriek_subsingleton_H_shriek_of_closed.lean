-- Prove2me | Theorems.hex_6c.hex_60.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_closed
-- name    : WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:49.169321+00:00
-- url     : https://prove2.me/theorems/6c604c71-2abd-538a-ad33-fcb3f887f173
-- title:
--   Cohomology of $j_!F$ vanishes above twice the dimension of a closed subscheme containing $U$
-- statement:
--   Let $K$ be algebraically closed, $j:U\to P$ an open immersion, $\iota:Z\to P$ a closed immersion whose image contains $j(U)$, with $Z$ finite over $\mathbb P^N_K$ and $\dim Z\le n$ (universe $0$). For $\ell\ne\operatorname{char}K$ and $F$ killed by $\ell$ with $j_!F$ constructible, $H^r(P,j_!F)=0$ for $r>2n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
open WeilConjectures.Etale
open WeilConjectures.TraceFormula
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_of_closed {K : Type} [Field K] [IsAlgClosed K] {U P Z : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (ι : Z ⟶ P) [IsClosedImmersion ι]
    (hsub : Set.range j.base ⊆ Set.range ι.base) {N n : ℕ} (a : Z ⟶ Proj.PS K N) [IsFinite a]
    (hdim : topologicalKrullDim Z ≤ n) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U)
    (hF : IsConstructibleTorsion ((shriek j).obj F)) (hℓF : ℓ • 𝟙 F = 0) (r : ℕ)
    (hr : 2 * n < r) : Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by sorry
