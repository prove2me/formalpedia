-- Prove2me | Theorems.hex_64.hex_51.Thm_NRR_SignedInterval_compact_univ
-- name    : NRR.SignedInterval.compact_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:54.583248+00:00
-- url     : https://prove2.me/theorems/64517b83-cf48-5a77-91b3-5dcd35ece7cd
-- title:
--   Signed Interval: compact univ
-- statement:
--   The whole signed interval is compact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L72-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L72-L73

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.compact_univ : IsCompact (Set.univ : Set SignedInterval) := by sorry
