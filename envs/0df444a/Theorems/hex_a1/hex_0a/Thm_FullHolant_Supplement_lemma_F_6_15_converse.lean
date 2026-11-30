-- Prove2me | Theorems.hex_a1.hex_0a.Thm_FullHolant_Supplement_lemma_F_6_15_converse
-- name    : FullHolant.Supplement.lemma_F_6_15_converse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:33:40.915749+00:00
-- url     : https://prove2.me/theorems/a10a1eba-7883-52d9-bd56-571dfe780c77
-- title:
--   Lemma F.6.15 (converse) — the arrays in alternatives 1 and 2 pass every phase contraction
-- statement:
--   Let $N \ge 3$ and $\mu_N = \{z \in \mathbb C : z^N = 1\}$. For an even quaternary Walsh array $\tilde q$ with endpoints $p = \tilde q_{0000}$, $t = \tilde q_{1111}$ and complementary pairs $B_I = (x_I, x_{I^c})$, the contraction with the phase kernel at phase $s \in \mu_N$ on the variable pair $I$ has the diagonal Walsh tensor
--   $$\mathrm{diag}\bigl(p - s\,x_I,\ x_{I^c} - s\,t\bigr).$$
--   By (F.26), only the endpoint pair and the pair $B_I$ enter. Call a diagonal pair $(u, v)$ **admissible** if either $u = v = 0$ (zero contraction), or
--   $$(u, v) = c\,(1, -\eta) \quad\text{for some } c \neq 0,\ \eta \in \mu_N.$$
--   The second case is a nonsingular binary proportional to $D(\eta)Z$, whose Walsh transfer class $[D(\eta)]$ lies in $C_N$.
--
--   Fix $s \in \mu_N$. Then:
--
--   1. **Both orders.** If $(u, v)$ is admissible, so is $(v, u)$.
--   2. **Alternative 1, nonzero pair.** If $p \neq 0$, $\lambda, \alpha \in \mu_N$, $t = p\lambda$ and $B_I = (-p\lambda\alpha^{-1}, -p\alpha)$, then $(p - s x_I,\ x_{I^c} - s t)$ is admissible.
--   3. **Alternative 1, zero pair.** If $p \neq 0$, $\lambda \in \mu_N$, $t = p\lambda$ and $B_I = (0, 0)$, then $(p,\ -s t)$ is admissible.
--   4. **Alternative 2, nonzero pair.** If $p = t = 0$, $\rho \neq 0$, $\alpha \in \mu_N$ and $B_I = \rho(1, \alpha)$, then $(-s\rho,\ \rho\alpha)$ is admissible.
--   5. **Alternative 2, zero pair.** If $p = t = 0$ and $B_I = (0, 0)$, the contraction is zero.
--
--   Together these prove the converse clause of Lemma F.6.15. Every even Walsh array in the two alternatives satisfies the contraction hypothesis, in both orders of the residual pair and for every phase. The arrays built in Theorem F.6.31 therefore stay inside the cyclic case.
--
--   **Formalization Note.** The admissibility predicate is a hypothesis `ok` with an explicit characterization `hok`. The diagonal entries are written exactly as $A - sB$ from (F.26).
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.15, last sentence ('Conversely, every even Walsh coefficient array in these alternatives satisfies the stated contraction condition under every phase contraction'), p.F-39 (PDF p.57); alternatives (F.22) and 'B_I = ρ_I(1, α_I)'; contraction formula (F.26) and 'A binary with Walsh transfer class [D(t)] has Walsh tensor proportional to D(t)Z = diag(1, −t)', p.F-47.

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_15_converse (N : ℕ) (hN : 3 ≤ N) (ok : ℂ → ℂ → Prop)
    (hok : ∀ u v : ℂ, ok u v ↔
      (u = 0 ∧ v = 0) ∨ ∃ c η : ℂ, c ≠ 0 ∧ η ^ N = 1 ∧ u = c ∧ v = -(c * η))
    (s : ℂ) (hs : s ^ N = 1) :
    (∀ u v : ℂ, ok u v → ok v u) ∧
    (∀ p lam α : ℂ, p ≠ 0 → lam ^ N = 1 → α ^ N = 1 →
      ok (p - s * (-(p * lam * α⁻¹))) (-(p * α) - s * (p * lam))) ∧
    (∀ p lam : ℂ, p ≠ 0 → lam ^ N = 1 → ok (p - s * 0) (0 - s * (p * lam))) ∧
    (∀ ρ α : ℂ, ρ ≠ 0 → α ^ N = 1 → ok (0 - s * ρ) (ρ * α - s * 0)) ∧
    ok (0 - s * 0) (0 - s * 0) := by sorry

end FullHolant.Supplement
