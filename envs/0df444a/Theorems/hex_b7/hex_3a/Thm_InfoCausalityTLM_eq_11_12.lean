-- Prove2me | Theorems.hex_b7.hex_3a.Thm_InfoCausalityTLM_eq_11_12
-- name    : InfoCausalityTLM.eq_11_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:05.095395+00:00
-- url     : https://prove2.me/theorems/b73ace7b-6ff0-5c3f-af41-6823b0b746f1
-- title:
--   Eqs. (11)–(12) — under the van Dam protocol the box (9) gives $\tfrac14\log_25+\tfrac3{10}\log_23>1$ and violates generalized IC
-- statement:
--   Consider the van Dam protocol: uniform independent inputs ($\varepsilon=0$) and the perfect binary channel $m'=m=a\oplus x_0$. Then:
--
--   1. for every behaviour, $\sum_aP(m\mid x_0,x_1,a)P(a,b\mid x_0\oplus x_1,y)=P(m\oplus x_0,b\mid x_0\oplus x_1,y)$ (11);
--   2. for the box (9), the left-hand side of (2) equals $\tfrac14\log_25+\tfrac3{10}\log_23$ (12);
--   3. the right-hand side $I(m;m')$ equals $1$;
--   4. $\tfrac14\log_25+\tfrac3{10}\log_23>1$;
--   5. hence the box (9) violates generalized information causality.
--
--   Differences from the source:
--   - generalization: (11) for the box (9) → (11) for every behaviour $P$; reason: the identity uses only $m=a\oplus x_0$, and specializes to the box (9)
--   - encoding: $\log$ in (12) → $\log_2$, information in bits; reason: the paper chooses base 2 ("if we choose the logarithm to be base 2", p. 4)
--   - reading: $I(m;m')$ with $m=a\oplus x_0$ → $I(m;m')$ with Alice's record $m=(x_0,x_1,a)$ as in (2); reason: the van Dam channel's output is a function of the record through $a\oplus x_0$, so both mutual informations equal $H(m')=1$
--   - reading: "i.e., a violation of the IC principle" → $\neg$`ParityGIC` for the box (9); reason: the van Dam protocol is a member of the parity family ($\varepsilon=0$, deterministic channel on $(x_0,x_1,a)$)
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eqs. (11)–(12), p. 4

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Definitions.hex_5c.hex_97.Def_InfoCausalityTLM_BoxP9

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eqs. (11)–(12), p. 4, for the van Dam protocol
(`ε = 0`, perfect channel `m' = a ⊕ x0`), logarithms base 2:
(i) Eq. (11): `∑_a P(m | x0, x1, a) P(a, b | x0 ⊕ x1, y) = P(m ⊕ x0, b | x0 ⊕ x1, y)`;
(ii) for the box (9), the left-hand side of (2) equals `(1/4) log₂ 5 + (3/10) log₂ 3` (Eq. (12));
(iii) the right-hand side `I(m; m')` equals `1`; (iv) `(1/4) log₂ 5 + (3/10) log₂ 3 > 1`;
(v) hence the box (9) violates generalized IC. -/
theorem eq_11_12 :
    (∀ (P : Behaviour) (x0 x1 y m b : Fin 2),
      ∑ a, vanDamChannel x0 x1 a m * P a b (x0 + x1) y = P (m + x0) b (x0 + x1) y) ∧
    gicLHS P9 0 vanDamChannel = 1 / 4 * Real.logb 2 5 + 3 / 10 * Real.logb 2 3 ∧
    gicRHS P9 0 vanDamChannel = 1 ∧
    1 < 1 / 4 * Real.logb 2 5 + 3 / 10 * Real.logb 2 3 ∧
    ¬ ParityGIC P9 := by sorry

end InfoCausalityTLM
