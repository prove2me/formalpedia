-- Prove2me | Theorems.hex_a3.hex_61.Thm_WeilConjectures_Etale_RfShriek_subsingleton_stalk_proj
-- name    : WeilConjectures.Etale.RfShriek.subsingleton_stalk_proj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:03.458579+00:00
-- url     : https://prove2.me/theorems/a36170b8-c27c-55fd-b46e-515aa4d82c16
-- title:
--   Stalks of $R^q\bar f_*j_!F$ vanish above twice the fibre dimension at geometric points
-- statement:
--   Let $j:U\to P$ be an open immersion and $\bar f:P\to S$ proper, $S$ locally noetherian, $\bar f$ locally projective over a perfect field $K$, $d$ a bound for the dimensions of the fibres of $\bar f\circ j$, and $\ell$ invertible on $S$ (universe $0$). For $F$ killed by $\ell^N$, $q>2d$ and a geometric point $s$ of $S$ with separably closed field algebraic over the residue field, the stalk of $R^q\bar f_*(j_!F)$ at $s$ is zero.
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

theorem WeilConjectures.Etale.RfShriek.subsingleton_stalk_proj {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (fbar : P ⟶ S) [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U) (N : ℕ)
    (hN : (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (hs : (S.descResidueField (Scheme.stalkClosedPointTo s)).hom.IsIntegral) :
    Subsingleton (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage fbar q).obj ((shriek j).obj F)))) := by sorry
