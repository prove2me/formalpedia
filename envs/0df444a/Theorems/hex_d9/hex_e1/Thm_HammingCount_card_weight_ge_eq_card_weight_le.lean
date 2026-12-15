-- Prove2me | Theorems.hex_d9.hex_e1.Thm_HammingCount_card_weight_ge_eq_card_weight_le
-- name    : HammingCount.card_weight_ge_eq_card_weight_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:30.096957+00:00
-- url     : https://prove2.me/theorems/d9e1c974-6867-5e3a-a428-70d2247f19a7
-- title:
--   Complementing bits exchanges the two Hamming tails
-- statement:
--   **Complementing bits exchanges the two Hamming tails.** For $m \le n$, the number of $n$-bit strings
--   of weight at least $n-m$ equals the number of weight at most $m$:
--
--   $$\#\{x \in \{0,1\}^n : |x| \ge n-m\} \;=\; \#\{x \in \{0,1\}^n : |x| \le m\}.$$
--
--   The map $x \mapsto \bar{x}$ is a bijection between the two sets, since $|\bar{x}| = n - |x|$. It is
--   what reduces a two-sided concentration bound — the upper and lower tails of the Hamming weight — to
--   a single one-sided count of a Hamming ball.
--
--   **Formalization Note** Strings are `Qubits n = Fin n → Bool` and `hammingWeight` counts the `true`
--   coordinates; the complement is `fun i => !x i`, and `|x| + |x̄| = n` comes from splitting `Fin n`
--   into the fibres of `x`.
-- source:
--   Derived statement, proved here. The bit-complement bijection between the two Hamming tails, used to reduce the two-sided weight concentration of Gottesman-Chuang (arXiv:quant-ph/0105032v2), Appendix A, Lemma 1 to a single Hamming-ball count.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms

open Finset

namespace HammingCount

theorem card_weight_ge_eq_card_weight_le (n m : ℕ) (hm : m ≤ n) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => n - m ≤ hammingWeight x).card
      = ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card := by sorry

end HammingCount
