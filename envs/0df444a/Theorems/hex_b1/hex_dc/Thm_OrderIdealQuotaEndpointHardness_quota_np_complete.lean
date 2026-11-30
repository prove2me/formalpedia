-- Prove2me | Theorems.hex_b1.hex_dc.Thm_OrderIdealQuotaEndpointHardness_quota_np_complete
-- name    : OrderIdealQuotaEndpointHardness.quota_np_complete
-- status  : Open
-- author  : @hao jia
-- created : 2026-11-30T14:19:48.521364+00:00
-- url     : https://prove2.me/theorems/b1dcf006-76bb-5ab4-92b8-d9bdb1e9df3f
-- title:
--   NP-completeness of exact-red, blue-quota two-layer ideals
-- statement:
--   Open candidate. For the explicitly encoded language of valid two-layer instances with exactly two distinct red predecessors per blue object (different blue objects may have the same predecessor pair), deciding whether an ideal contains exactly k red objects and at least t blue objects is in NP, and every language in the stated Boolean-string NP class has a polynomial-time many-one reduction to it. NP verifiers and reductions are actual Turing.TM2ComputableInPolyTime machines with polynomial bounds. Malformed encodings and invalid endpoints are rejected. No originality is claimed.
-- source:
--   S03:306

import Definitions.hex_1d.hex_0f.Def_Def_OrderIdealQuotaEndpointHardness

theorem OrderIdealQuotaEndpointHardness.quota_np_complete : OrderIdealQuotaEndpointHardness.QuotaNPCompleteStatement := by sorry
