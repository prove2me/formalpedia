-- Prove2me | Theorems.hex_d9.hex_49.Thm_Antihydra_tail_dyadic_avoidance
-- name    : Antihydra.tail_dyadic_avoidance
-- status  : Open
-- author  : @sammas24
-- created : 2026-11-28T16:07:20.904742+00:00
-- url     : https://prove2.me/theorems/d949f4c1-5945-445a-ba35-3b9acc748a96
-- title:
--   Antihydra tail entries avoid a forbidden dyadic congruence
-- statement:
--   Let the original Antihydra trajectory start at $a_0=8$, $b_0=0$, with $a_{n+1}=\lfloor3a_n/2\rfloor$ and the counter gaining two on even states and losing one on odd states. Put
--
--   $$r_n=v_2(\lfloor3a_n/2\rfloor-1),\qquad m_n=n+1+r_n.$$
--
--   The proposed tail avoidance estimate is
--
--   $$a_n\equiv2\pmod4,\quad b_n\ge0,\quad m_n>100000\quad\Longrightarrow\quad 2^{b_n+4}\nmid(3a_n-2).$$
--
--   This excludes one dyadic congruence at the current even state, rather than assuming a bound on a future counter. It is an open child conjecture, not an established exclusion. Under the entry hypotheses, divisibility by this power is precisely the obstruction to nonnegative counter at the following odd-run endpoint.
--
--   **Formalization Note.** The exponent uses the natural conversion of $b_n$, justified by the explicit hypothesis $b_n\ge0$.
-- source:
--   Elementary supporting derivation from the recursive AntihydraTwoOrder definition and the BMO#2 recurrence, beaver_math_olympiad_problem_2_antihydra, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/BeaverMathOlympiad.lean. These supporting valuation and avoidance statements are not quoted from that source.

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder

theorem Antihydra.tail_dyadic_avoidance
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, a n % 4 = 2 → 0 ≤ b n →
      100000 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1) →
      ¬ (2 ^ ((b n).toNat + 4) ∣ 3 * a n - 2) := by sorry
