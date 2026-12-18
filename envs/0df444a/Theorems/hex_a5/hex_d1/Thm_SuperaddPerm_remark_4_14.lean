-- Prove2me | Theorems.hex_a5.hex_d1.Thm_SuperaddPerm_remark_4_14
-- name    : SuperaddPerm.remark_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:09.398059+00:00
-- url     : https://prove2.me/theorems/a5d113fc-1261-518d-b516-5a76b50e9b3d
-- title:
--   Remark 4.14 — $116216.7340<\log_{10}N_{\rm NA}<116216.7343$, $N_{\rm NA}\le5.422\times10^{116216}$, $\dim(\text{input})\le7.920\times10^{116225}$
-- statement:
--   Direct evaluation of (197) gives $116216.7340<\log_{10}N_{\rm NA}<116216.7343$ (201). Thus $N_{\rm NA}$ has $116\,217$ decimal digits and $N_{\rm NA}\le5.422\times10^{116216}$ (202). The input dimension $1\,460\,730\,375\,(N_{\rm NA}-1)$ has $116\,226$ decimal digits, with $\dim(\text{input})\le7.920\times10^{116225}$ (203).
--
--   Differences from the source:
--   - encoding: N_NA ≤ 5.422 × 10^116216; dim(input) ≤ 7.920 × 10^116225; 'has d decimal digits' → N_NA ≤ 5422 · 10^116213, 1460730375 (N_NA − 1) ≤ 7920 · 10^116222 in ℕ; (Nat.digits 10 n).length = d; reason: exact natural-number forms of the same inequalities; dim(input) = 1460730375 (N_NA − 1) by (200)
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Remark 4.14, p. 29

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

namespace SuperaddPerm

/-- Remark 4.14 (Scale and status of the numerical estimate), arXiv:2608.25961v2, pp. 29-30.
`116216.7340 < log₁₀ N_NA < 116216.7343` (201); `N_NA` has `116 217` decimal digits and
`N_NA ≤ 5.422 × 10^116216` (202); the input dimension `1 460 730 375 (N_NA − 1)` has `116 226`
decimal digits and is `≤ 7.920 × 10^116225` (203). -/
theorem remark_4_14 :
    (116216.7340 : ℝ) < Real.logb 10 NNA ∧ Real.logb 10 NNA < 116216.7343 ∧
    (Nat.digits 10 NNA).length = 116217 ∧ NNA ≤ 5422 * 10 ^ 116213 ∧
    (Nat.digits 10 (1460730375 * (NNA - 1))).length = 116226 ∧
    1460730375 * (NNA - 1) ≤ 7920 * 10 ^ 116222 := by sorry

end SuperaddPerm
