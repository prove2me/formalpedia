-- Prove2me | Theorems.hex_54.hex_90.Thm_WeilConjectures_TraceFormula_Assembly_finite_Hfin
-- name    : WeilConjectures.TraceFormula.Assembly.finite_Hfin
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:16.688468+00:00
-- url     : https://prove2.me/theorems/5490808d-4006-5624-8d79-ce1f46350f12
-- title:
--   Finiteness of étale cohomology with coefficients Z/l^(n+1) from finiteness with Z/l
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme and $i\ge 0$. If $H^i(X,\mathbb Z/\ell)$ is finite, then $H^i(X,\mathbb Z/\ell^{\nu+1})$ is finite for every $\nu\ge 0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.11 (dévissage along 0 → ℓM → M → M/ℓM → 0). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

set_option autoImplicit false
open WeilConjectures.TraceFormula.Assembly
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula
universe u v

theorem WeilConjectures.TraceFormula.Assembly.finite_Hfin (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (i : ℕ) (h0 : Finite (Hfin ℓ X 0 i)) : ∀ ν, Finite (Hfin ℓ X ν i) := by sorry
