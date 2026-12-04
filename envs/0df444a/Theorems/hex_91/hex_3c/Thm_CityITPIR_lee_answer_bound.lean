-- Prove2me | Theorems.hex_91.hex_3c.Thm_CityITPIR_lee_answer_bound
-- name    : CityITPIR.lee_answer_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T04:00:27.851155+00:00
-- url     : https://prove2.me/theorems/913cb465-2370-56d6-863d-64f60d2b2892
-- title:
--   Answer-length bound for 2-server PIR
-- statement:
--   For every perfectly correct, perfectly private one-round 2-server PIR scheme for $n$-bit databases with answer alphabets $A_0, A_1$ and total communication $C$ bits,
--   $$n \le 11\,(|A_0|+|A_1|)\,(C+1).$$
--   Equivalently, the longer answer has at least $\log_2 n - \log_2(C+1) - O(1)$ bits. (Quantum argument: a one-copy superposition over both servers' query–answer pairs, an observable with mean $(-1)^{x_i}$ and second moment at most $(|A_0|+|A_1|)/2$, many copies, and Nayak's random-access-code bound.)
-- source:
--   Keewoo Lee, Information-theoretic two-server PIR requires (6 − o(1)) log n bits of communication, https://eprint.iacr.org/2026/1959 (answer-length step of the main theorem)

import Definitions.hex_3c.hex_3b.Def_CityITPIR

namespace CityITPIR

/-- **Answer-length bound for 2-server PIR (Lee 2026, via a one-copy quantum readout and
Nayak's random-access-code bound).** Every perfectly correct, perfectly private one-round
2-server PIR scheme for `n`-bit databases satisfies
`n ≤ 11 · (|A₀| + |A₁|) · (C + 1)`, where `C` is the total communication; in particular the
longest answer has at least `log₂ n − log₂ (C + 1) − O(1)` bits. -/
theorem lee_answer_bound {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Fin 2 → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    n ≤ 11 * (Fintype.card (A 0) + Fintype.card (A 1)) * (P.commBits + 1) := by sorry

end CityITPIR
