-- Prove2me | Theorems.hex_7f.hex_62.Thm_Polynomial_henselianOrigin_completion_powerSeries_faithfullyFlat
-- name    : Polynomial.henselianOrigin_completion_powerSeries_faithfullyFlat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:19:53.773765+00:00
-- url     : https://prove2.me/theorems/7f62eba5-ba70-5014-b9b3-97713b113350
-- title:
--   $R\langle t\rangle\to R[[t]]$ is faithfully flat
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. $e$ is a ring isomorphism from the $t$-adic completion of $R\langle t\rangle$ to $R[[t]]$ compatible with truncations: for every $n$, the image of $z$ in $R\langle t\rangle/(t^n)\cong R[t]/(t^n)$ is the truncation of $e(z)$. For a noetherian henselian local ring $R$ there is such an $e$ for which $R\langle t\rangle\to R[[t]]$ is injective and faithfully flat.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 39.17 (tag 00HR), p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianOrigin_completion_powerSeries_faithfullyFlat
    (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R]
    [hNoeth : IsNoetherianRing R] :
    ∃ e : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R) ≃+* PowerSeries R,
      (∀ (n : ℕ) (z : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)),
        henselianPowerQuotientEquiv R n (henselianCompletionEval R n z) =
          Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (e z))) ∧
      Function.Injective
        (e.toRingHom.comp (algebraMap (henselianOrigin R)
          (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)))) ∧
      (e.toRingHom.comp (algebraMap (henselianOrigin R)
        (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)))).FaithfullyFlat := by sorry
