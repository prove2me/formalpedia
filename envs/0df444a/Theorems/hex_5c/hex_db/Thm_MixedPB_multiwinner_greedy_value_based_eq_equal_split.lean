-- Prove2me | Theorems.hex_5c.hex_db.Thm_MixedPB_multiwinner_greedy_value_based_eq_equal_split
-- name    : MixedPB.multiwinner_greedy_value_based_eq_equal_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:02:49.950286+00:00
-- url     : https://prove2.me/theorems/5cdb42b5-1b4b-59ad-bb96-c81fd1934268
-- title:
--   Multiwinner: after Greedy, Value-Based = Equal-Split payments
-- statement:
--   **After Greedy, Value-Based and Equal-Split payments coincide in multiwinner instances.**
--
--   Let $I$ be a multiwinner instance (every project costs $1$), and use cost satisfaction, so the value of a project is $v(p)=|N_p|\,c(p)/c(p)=|N_p|$. Let $P_0$ be an outcome of Greedy (either variant, any tie-breaking) started from the empty set with some budget $B_G$. Let $\pi$ be the Value-Based payment profile for $P_0$ with MES budget $B_{\mathrm{MES}}$ and threshold value $v^*$:
--
--   $$
--   \pi_i=\sum_{p\in A_i\cap P_0}\frac{c(p)}{\max\{v(p),v^*\}} .
--   $$
--
--   Then $\pi$ is the Equal-Split payment profile for $P_0$:
--
--   $$
--   \pi_i=\sum_{p\in A_i\cap P_0}\frac{c(p)}{|N_p|}\qquad\text{for every voter } i .
--   $$
--
--   This is the observation in the proof of Corollary 1 that "the Equal-Split and Value-Based methods are equivalent when $P_0$ was selected by Greedy, as the value of every project in $P_0$ is weakly higher than the threshold value". It is the step that transfers the Value-Based guarantee (Theorem 2) to Equal-Split after Greedy in the multiwinner setting.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, proof of Corollary 1 (appendix): "the Equal-Split and Value-Based methods are equivalent when P0 was selected by Greedy, as the value of every project in P0 is weakly higher than the threshold value".

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

theorem multiwinner_greedy_value_based_eq_equal_split {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant)
    (B_G B_MES : ℝ) (P₀ : Finset P) (hG : IsGreedyOutcome I v B_G ∅ P₀) (π : Fin n → ℝ)
    (vstar : ℝ) (hVB : IsValueBasedPayment I I.cost B_MES P₀ π vstar) :
    IsEqualSplitPayment I P₀ π := by sorry

end MixedPB
