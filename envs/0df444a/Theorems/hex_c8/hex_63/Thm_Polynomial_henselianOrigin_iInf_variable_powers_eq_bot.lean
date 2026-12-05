-- Prove2me | Theorems.hex_c8.hex_63.Thm_Polynomial_henselianOrigin_iInf_variable_powers_eq_bot
-- name    : Polynomial.henselianOrigin_iInf_variable_powers_eq_bot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:29.841509+00:00
-- url     : https://prove2.me/theorems/c863122d-f083-53c4-a052-8cfb336c08f0
-- title:
--   $\bigcap_nt^nR\langle t\rangle=0$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. If $R$ is noetherian local, then $\bigcap_n(t)^n=0$ in $R\langle t\rangle$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 51.4 (tag 00IP), Krull's intersection theorem, p. 121. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianOrigin_iInf_variable_powers_eq_bot
    (R : Type u) [hRing : CommRing R] [hLocal : IsLocalRing R]
    [hNoetherian : IsNoetherianRing R] :
    (⨅ n : ℕ, (Ideal.span
      {algebraMap R[X] (henselianOrigin R) (X : R[X])}) ^ n) = ⊥ := by sorry
