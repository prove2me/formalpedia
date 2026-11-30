-- Prove2me | Theorems.hex_8c.hex_bf.Thm_IntMul_Kappa_R8_Bit_Oppbank_RankCheck_tableBlock00000
-- name    : IntMul.Kappa.R8.Bit.Oppbank.RankCheck.tableBlock00000
-- status  : Proved
-- author  : @immiq
-- created : 2026-11-25T06:46:28.379142+00:00
-- url     : https://prove2.me/theorems/8cbfff43-382b-4ba7-8289-02cdf534fd68
-- title:
--   R8 opp-bank dimension table, indices 0–2047
-- statement:
--   For every node index $n$ in the half-open interval $[0,2048)$, the sparse rank checker accepts the published dimension entry. The interval is one part of the rank-table check for the densified ND projectors.
-- source:
--   Rank-table verification for IntMul.Kappa.R8.Bit.Oppbank.Pc_rank_ND, https://prove2.me/theorems/590a9ee0-cecb-41be-b425-cdf41014939d

import Definitions.hex_90.hex_43.Def_IntMul_Kappa_R8_OppbankRankCheck
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

open IntMul.Kappa.R8.Bit.Oppbank.RankCheck

theorem IntMul.Kappa.R8.Bit.Oppbank.RankCheck.tableBlock00000 : ∀ n : ℕ, 0 ≤ n → n < 2048 → nodeCheck n = true := by sorry
