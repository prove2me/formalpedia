-- Prove2me | Theorems.hex_67.hex_71.Thm_WeilConjectures_Etale_faithfullyFlat_formalCompletionMap
-- name    : WeilConjectures.Etale.faithfullyFlat_formalCompletionMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:52.771506+00:00
-- url     : https://prove2.me/theorems/6771454a-985a-5e5a-8979-ea1fbd984e45
-- title:
--   $A\langle t\rangle\to A[[t]]$ is faithfully flat
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. For $A$ a noetherian henselian local ring and $e_C$ compatible with truncations, the map $A\langle t\rangle\to A[[t]]$ is faithfully flat.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.faithfullyFlat_formalCompletionMap (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A]
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (hT : ∀ n z, Polynomial.henselianPowerQuotientEquiv A n
        (Polynomial.henselianCompletionEval A n z) =
      Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n) (PowerSeries.trunc n (eC z))) :
    (formalCompletionMap A eC).FaithfullyFlat := by sorry
