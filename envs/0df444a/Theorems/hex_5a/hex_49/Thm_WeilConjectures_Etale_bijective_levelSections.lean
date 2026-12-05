-- Prove2me | Theorems.hex_5a.hex_49.Thm_WeilConjectures_Etale_bijective_levelSections
-- name    : WeilConjectures.Etale.bijective_levelSections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:48.196346+00:00
-- url     : https://prove2.me/theorems/5a49930d-0128-58f2-b7b8-6e22fe261ee4
-- title:
--   $\Gamma(\hat U_m,\mathcal O)=A[[t]]/(t^{m+1})$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Let $A$ be a noetherian integrally closed henselian local domain, $V$ open with complement of codimension $\ge2$ and a `TruncationComparison` given. For every $m$, $A[[t]]/(t^{m+1})\to\Gamma(\hat U_m,\mathcal O)$ is bijective.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale.FormalCoverTrivializations

theorem WeilConjectures.Etale.bijective_levelSections (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A) (tc : TruncationComparison A V eC) (m : ℕ) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection (completedOpen A V eC) m).appTop) := by sorry
