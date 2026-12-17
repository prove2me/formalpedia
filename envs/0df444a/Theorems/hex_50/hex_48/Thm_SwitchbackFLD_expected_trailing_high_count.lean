-- Prove2me | Theorems.hex_50.hex_48.Thm_SwitchbackFLD_expected_trailing_high_count
-- name    : SwitchbackFLD.expected_trailing_high_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:41.283222+00:00
-- url     : https://prove2.me/theorems/5048a561-3065-58c0-ad89-eeb0bcc980bb
-- title:
--   Expected number of arrival periods after the final discount
-- statement:
--   At a deterministic horizon $T$, let $R_T$ count the periods after the last low price, counting every period if all prices were high. Under independent price draws with high-price probability $q_0$,
--   $$
--   \mathbb E[R_T]\le \frac{1}{1-q_0}.
--   $$
--
--   This bounds the number of periods whose willing buyers may still be waiting when the seller stops observing sales.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2, pp. 36–37, trailing-run calculation. The displayed bound is weakened by dropping the numerator $q_0$.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD

theorem SwitchbackFLD.expected_trailing_high_count (Q : Fin 2 → ℝ) (hq : ∀ i, 0 < Q i) (hs : ∑ i, Q i = 1) (T : ℕ) :
    (∑ j : Fin T → Fin 2, (∏ k, Q (j k)) *
      ∑ t ∈ Finset.Icc 1 T, (if ∃ u ∈ Finset.Icc t T, extendPath j (u-1) ≠ 0 then 0 else 1)) ≤ 1 / (1-Q 0) := by sorry
