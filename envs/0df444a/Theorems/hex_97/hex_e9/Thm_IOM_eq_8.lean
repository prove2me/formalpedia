-- Prove2me | Theorems.hex_97.hex_e9.Thm_IOM_eq_8
-- name    : IOM.eq_8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:41:19.413817+00:00
-- url     : https://prove2.me/theorems/97e930b4-5358-5247-bb36-3006ca82be1e
-- title:
--   §5.3, eq. (8) — the distinguishing attack's advantage
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be the adversary of §5.3: it queries $(N_1, \varepsilon, 0^{5 \cdot 128})$ and $(N_2, \varepsilon, 0^{128})$, with $N_1 = 0^{68} \,\|\, 0010$ and $N_2 = 0^{68} \,\|\, 0110$, receives $(C_1, T_1)$ and $(C_2, T_2)$, splits $C_1$ into blocks $C_1[1], \ldots, C_1[5]$, and outputs 1 if $C_1[1] = C_2$ or $C_1[2] = C_2$ or $C_1[3] = C_2$ or $C_1[5] = C_2$. Then its privacy advantage against GCM with a uniformly random function $F : \{0,1\}^{128} \to \{0,1\}^{128}$ in place of the blockcipher is exactly
--   $$\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Rand}(n), \tau]}(\mathcal{A}) = \Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_F} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] = \frac{94\,(1 - 2^{-128})^4}{2^{128}}.$$
--
--   **Correction.** The paper prints $\ge 94/2^n$, which is false ([`IOM.eq_8_printed`](https://prove2.me/theorems/43e0bd68-d87a-5a8f-9839-bc5441da58aa), disproved): the exact value is $94(1 - 2^{-128})^4/2^{128}$, slightly smaller. The paper's argument counts the 94 keys on which $\mathcal{A}$ outputs 1 for certain but overlooks that, on those keys, $\mathcal{A}$ would also have output 1 with the random-bits oracle's probability $1 - (1 - 2^{-128})^4$. This statement asserts the exact value.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 7, §5.3, eq. (8)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_8 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) :
    advPriv τ randFunc attackAdv = 94 * (1 - 1 / 2 ^ 128) ^ 4 / 2 ^ 128 := by sorry

end IOM
