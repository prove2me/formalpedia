-- Prove2me | Theorems.hex_bd.hex_e2.Thm_FullHolant_Supplement_lemma_F_5_2_charge_arithmetic
-- name    : FullHolant.Supplement.lemma_F_5_2_charge_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:14.328504+00:00
-- url     : https://prove2.me/theorems/bde275ca-f6ff-525b-b83b-2ce839521c7e
-- title:
--   Lemma F.5.2 / Remark F.5.3 — charge arithmetic: divisible charges in $[-d,d]$, self-loops, pairwise balancing multiplicities
-- statement:
--   Four arithmetic steps in the proof of Lemma F.5.2 and in Remark F.5.3.
--
--   1. **Divisible charges in a window.** If $d \ge 1$, $d \mid c$ and $-d \le c \le d$, then $c \in \{-d, 0, d\}$. At arity $2d$, every supported half-charge is divisible by $d$ and lies in $[-d,d]$, so the support lies in $\mathrm{HW}^{=}_{2d} \cup \{0^{2d},1^{2d}\}$.
--   2. **Self-loops preserve charge.** Removing one $0$ and one $1$ from a string of arity $r+2$ and weight $w$ leaves the doubled charge unchanged:
--   $$2(w-1) - r = 2w - (r+2).$$
--   3. **No fixed gadget has both endpoints (Remark F.5.3).** If every supported boundary input has the same half-charge $a - b$, where $a$ and $b$ count the $\mathrm{EXACT}^4_3$ and $\mathrm{EXACT}^4_1$ vertices, then the half-charges $d$ and $-d$ of the two endpoints of a mountain ($d \ge 1$) cannot both occur.
--   4. **Balancing a positive and a negative charge.** For positive integers $a, b$ with $g = \gcd(a,b)$, the positive multiplicities $b/g$ and $a/g$ satisfy
--   $$\frac{b}{g}\, a + \frac{a}{g}\,(-b) = 0.$$
--
--   Item 4 gives the strictly positive multiplicity vector $v$ with $\sum_c v_c c = 0$. Items 1–2 give the central support of the self-loop outputs $P, N$. Item 3 explains why the pinning case in Lemma F.5.2 cannot be avoided.
--
--   **Formalization Note.** Half-charges are integers, and the multiplicities in item 4 use natural-number division.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.5.2 ('If g = gcd(a,b), assigning multiplicity b/g to a and a/g to −b gives total half-charge zero ... Each X self-loop removes one zero and one one from every contributing input, so the supported half-charges remain divisible by d. At arity 2d, they lie between −d and d, giving supp(P) ∪ supp(N) ⊆ HW=_{2d} ∪ {0^{2d}, 1^{2d}}') and Remark F.5.3 ('charge conservation fixes the half-charge of every supported boundary input ... Such a gadget cannot have both endpoints of a mountain'), pp.F-25–F-27 (PDF pp.43–45).

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith

namespace FullHolant.Supplement

theorem lemma_F_5_2_charge_arithmetic :
    (∀ (d c : ℤ), 1 ≤ d → d ∣ c → -d ≤ c → c ≤ d → c = -d ∨ c = 0 ∨ c = d) ∧
    (∀ (r w : ℤ), 2 * (w - 1) - r = 2 * w - (r + 2)) ∧
    (∀ (a b d : ℤ), 1 ≤ d → ¬ (a - b = d ∧ a - b = -d)) ∧
    (∀ (a b : ℕ), 0 < a → 0 < b →
      ((b / Nat.gcd a b : ℕ) : ℤ) * a + ((a / Nat.gcd a b : ℕ) : ℤ) * (-(b : ℤ)) = 0 ∧
      0 < b / Nat.gcd a b ∧ 0 < a / Nat.gcd a b) := by sorry

end FullHolant.Supplement
