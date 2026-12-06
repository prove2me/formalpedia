-- Prove2me | Theorems.hex_8e.hex_2a.Thm_WeilConjectures_TraceFormula_Model_rk_eq_zero_of_minimal
-- name    : WeilConjectures.TraceFormula.Model.rk_eq_zero_of_minimal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:20.380537+00:00
-- url     : https://prove2.me/theorems/8e2aea79-d9ad-5779-87e4-c404bbd6b110
-- title:
--   A bounded minimal complex over Z/l^(n+1) has zero ranks beyond its cohomology
-- statement:
--   Let $\ell$ be a prime, $\nu\ge 0$, and $C$ a complex of finite free $\mathbb Z/\ell^{\nu+1}$-modules of ranks $r_i$ which is minimal (its differentials vanish modulo $\ell$). If $r_i=0$ for $i>M$ and $H^i(C)=0$ for $i>N$, then $r_i=0$ for all $i>N$.
-- source:
--   Nakayama's lemma (The Stacks Project, Algebra, Lemma 10.20.1, Tag 00DV), applied to a minimal complex. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification

set_option autoImplicit false
open Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal
universe u

theorem WeilConjectures.TraceFormula.Model.rk_eq_zero_of_minimal {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {r : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1))) r} (hC : IsMinimal C) {M N : ℕ}
    (hM : ∀ i, M < i → r i = 0) (hH : ∀ i, N < i → Subsingleton (C.H i)) :
    ∀ i, N < i → r i = 0 := by sorry
