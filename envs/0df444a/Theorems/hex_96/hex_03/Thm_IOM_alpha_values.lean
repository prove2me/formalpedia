-- Prove2me | Theorems.hex_96.hex_03.Thm_IOM_alpha_values
-- name    : IOM.alpha_values
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:46:19.965826+00:00
-- url     : https://prove2.me/theorems/96030e1d-6273-4c96-8b00-37564a601ee8
-- title:
--   §6.1 — α₀, …, α₅ are 1, 32, 31, 61, 30, 89
-- statement:
--   For $r \ge 0$ let $\alpha_r$ be the number of distinct 32-bit strings of the form $\mathsf{str}_{32}(\mathsf{int}(Y) + r \bmod 2^{32}) \oplus Y$ with $Y \in \{0,1\}^{32}$ (eq. (9)). Then $\alpha_0 = 1$, $\alpha_1 = 32$, $\alpha_2 = 31$, $\alpha_3 = 61$, $\alpha_4 = 30$ and $\alpha_5 = 89$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 8, §6.1, the values α_0, …, α_5

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem alpha_values :
    alpha 0 = 1 ∧ alpha 1 = 32 ∧ alpha 2 = 31 ∧ alpha 3 = 61 ∧ alpha 4 = 30 ∧ alpha 5 = 89 := by sorry

end IOM
