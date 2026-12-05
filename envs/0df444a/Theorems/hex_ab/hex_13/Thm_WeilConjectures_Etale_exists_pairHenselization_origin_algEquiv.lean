-- Prove2me | Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
-- name    : WeilConjectures.Etale.exists_pairHenselization_origin_algEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:19.52156+00:00
-- url     : https://prove2.me/theorems/ab13e112-de88-548f-aa77-ac05f9c153fd
-- title:
--   The two models of $A\{t\}$ agree
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. For a local ring $A$, $A\{t\}\cong A\langle t\rangle$ as $A[t]$-algebras.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemmas 12.1 (tag 0A02) and 12.3 (tag 0A03), p. 34–35. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing Polynomial
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_pairHenselization_origin_algEquiv
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A] :
    Nonempty (THens A (maximalIdeal A) ≃ₐ[(Polynomial A)] Polynomial.henselianOrigin A) := by sorry
