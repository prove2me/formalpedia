-- Prove2me | Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
-- name    : PrivPrivSPA.uniform_ac_winner_signal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:01.231327+00:00
-- url     : https://prove2.me/theorems/aa150d62-167a-5739-abe6-3542ebc2f361
-- title:
--   An interval signal can be a winning signal
-- statement:
--   For bidder $i$, let $\phi_i$ be uniform volume on the box region where $i$ has a highest coordinate. The uniform interval law is absolutely continuous with respect to the $i$th marginal of that restricted law:
--   $$U(a,b)\ll (s_i)_*\phi_i.$$
--   Thus almost every own signal can arise on the bidder’s winner region.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, pp. 17–18, uniform law on the designated-winner region in Lemma 3.5.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem PrivPrivSPA.uniform_ac_winner_signal {N : ℕ} (a b : ℝ) (hab : a < b) (i : Fin N) :
    uniformIoo a b ≪ (phiWin a b i).map (Function.eval i) := by sorry
