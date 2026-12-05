-- Prove2me | Theorems.hex_94.hex_c2.Thm_WeilConjectures_Etale_henselianOrigin_sections_restrict_bijective
-- name    : WeilConjectures.Etale.henselianOrigin_sections_restrict_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:27.52855+00:00
-- url     : https://prove2.me/theorems/94c2b086-2fb6-5ded-8880-3061617c9a0c
-- title:
--   Hartogs on $V'$: $\Gamma(\operatorname{Spec}A\langle t\rangle)\to\Gamma(V')$ is bijective
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A$ be a noetherian integrally closed local domain and $V$ open with complement of codimension $\ge2$. The restriction $A\langle t\rangle=\Gamma(\operatorname{Spec}A\langle t\rangle,\mathcal O)\to\Gamma(V',\mathcal O)$ is bijective.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0345), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.4 (tag 031S), Serre's criterion, p. 429. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.henselianOrigin_sections_restrict_bijective
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let R := Polynomial.henselianOrigin A
    let q : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) := by sorry
