-- Prove2me | Theorems.hex_9b.hex_63.Thm_FullHolant_Supplement_eq_F_9_eo_ars_binary
-- name    : FullHolant.Supplement.eq_F_9_eo_ars_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:25.627134+00:00
-- url     : https://prove2.me/theorems/9b633d8c-a23a-548e-85d3-b3c79a57fbf6
-- title:
--   Equation (F.9) — the binary EO–ARS signatures are exactly $(0,a,\bar a,0)$, and $\mathcal B_{\mathrm{ARS}}$ products are nonsingular matching products
-- statement:
--   A binary signature $f : \{0,1\}^2 \to \mathbb C$ is **EO** if $f(00) = f(11) = 0$. It has **arrow-reversal symmetry (ARS)** if
--   $$f(\bar x \bar y) = \overline{f(xy)} \quad\text{for all } x, y \in \{0,1\},$$
--   where $\bar x$ is the bitwise complement and the overline on the value is complex conjugation.
--
--   1. **Characterization (F.9).** $f$ is EO and ARS if and only if, for some $a \in \mathbb C$,
--   $$f = (f(00), f(01), f(10), f(11)) = (0,\ a,\ \bar a,\ 0).$$
--   2. **Nonsingularity.** If $a \neq 0$, the anti-diagonal entries satisfy $a\,\bar a \neq 0$.
--   3. **Matching products.** If $\lambda \neq 0$ and $a_1, \dots, a_m \neq 0$, then
--   $$\lambda \prod_{k=1}^m a_k\, \bar a_k \neq 0 .$$
--
--   The class $\mathcal B_{\mathrm{ARS}}$ consists of nonzero multiples of products, over perfect matchings, of the binaries in item 1 with $a \neq 0$. Items 2–3 verify the nonvanishing condition $\lambda \prod p_{uv} q_{uv} \neq 0$ in the definition of the matching-product class $\mathcal B_\times$, so $\mathcal B_{\mathrm{ARS}} \subseteq \mathcal B_\times$.
--
--   **Formalization Note.** Bits are `Bool`, and $f(xy)$ is written `f x y`. Conjugation is `starRingEnd ℂ`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.4.4 ('Arrow-reversal symmetry (ARS) means h(x) = \overline{h(x̄)} for every input x ... An EO–ARS binary is both EO and ARS without rescaling ... Let B_ARS consist of the nonzero scalar multiples of products on arbitrary perfect matchings ... of binary EO–ARS signatures (0, a, ā, 0), a ∈ Q^× (F.9)'), p.F-18 (PDF p.36); matching-product class B_× with λ ∏ p_uv q_uv ≠ 0 in §F.8.1, p.F-56 ('In particular, B_ARS ⊆ B_×').

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FullHolant.Supplement

theorem eq_F_9_eo_ars_binary :
    (∀ f : Bool → Bool → ℂ,
      ((f false false = 0 ∧ f true true = 0) ∧ (∀ x y : Bool, f (!x) (!y) = (starRingEnd ℂ) (f x y))) ↔
        ∃ a : ℂ, ∀ x y : Bool, f x y = if x = y then 0 else if x then (starRingEnd ℂ) a else a) ∧
    (∀ a : ℂ, a ≠ 0 → a * (starRingEnd ℂ) a ≠ 0) ∧
    (∀ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ), lam ≠ 0 → (∀ k, a k ≠ 0) →
      lam * ∏ k, (a k * (starRingEnd ℂ) (a k)) ≠ 0) := by sorry

end FullHolant.Supplement
