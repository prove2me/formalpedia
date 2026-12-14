-- Prove2me | Theorems.hex_b4.hex_c2.Thm_SimpleOmega94_matMulExp_le_ratFunc
-- name    : SimpleOmega94.matMulExp_le_ratFunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:49:53.959797+00:00
-- url     : https://prove2.me/theorems/b4c2f38c-4632-5b1a-a720-bf8fd28cb1ba
-- title:
--   Matrix multiplication exponent does not drop under rational function extension
-- statement:
--   Let $F$ be an arbitrary field and let $F(t)$ (`RatFunc F`) be the field of univariate rational functions over $F$. Then the tensor-rank matrix multiplication exponents satisfy
--
--   $$
--   \omega_F \le \omega_{F(t)}.
--   $$
--
--   Since $F(t)$ is always infinite, this allows reducing any upper bound on $\omega_F$ over an arbitrary (possibly finite) field $F$ to the case of an infinite base field without changing universes or invoking spectral extension.
-- source:
--   Self-contained proof of ω = 9/4, Section 1 (Lemma 1.3(2) finite-to-infinite field specialization)

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.FieldTheory.RatFunc.AsPolynomial

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem matMulExp_le_ratFunc (F : Type u) [Field F] :
    MME.matMulExp F ≤ MME.matMulExp (RatFunc F) := by
  sorry

end SimpleOmega94
