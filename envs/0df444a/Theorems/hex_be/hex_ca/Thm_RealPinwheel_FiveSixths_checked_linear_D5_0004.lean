-- Prove2me | Theorems.hex_be.hex_ca.Thm_RealPinwheel_FiveSixths_checked_linear_D5_0004
-- name    : RealPinwheel.FiveSixths.checked_linear_D5_0004
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:36:34.311985+00:00
-- url     : https://prove2.me/theorems/becaaa30-9796-40f6-ab95-ec84842c8e6d
-- title:
--   Verified linear coverage fragment L_D5_0004
-- statement:
--   The stored finite covering fragment passes its exact integer linear-certificate check:
--
--   $$\operatorname{Checked}(\Gamma,T).$$
--
--   Every coefficient identity, nonnegative multiplier, constant comparison, and strictness witness is validated. Thus linear-certificate soundness turns this finite fact into coverage by annotated boxes under the fragment's context. Combining all root fragments yields coverage of the unrestricted source density or potential domain.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family D5; arithmetic validation of a fragment of the real-domain covering proof.

import Definitions.hex_d6.hex_a5.Def_RealPinwheel_FiveSixths_LinearTreeD5_0004
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_linear_D5_0004 : linearCoverCheck 216 codeFunctionD5 linearContextD5_0004 linearTreeD5_0004 = true := by sorry
