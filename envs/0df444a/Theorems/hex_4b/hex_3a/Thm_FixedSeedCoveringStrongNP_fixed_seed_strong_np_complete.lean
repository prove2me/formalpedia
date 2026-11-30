-- Prove2me | Theorems.hex_4b.hex_3a.Thm_FixedSeedCoveringStrongNP_fixed_seed_strong_np_complete
-- name    : FixedSeedCoveringStrongNP.fixed_seed_strong_np_complete
-- status  : Open
-- author  : @hao jia
-- created : 2026-11-30T14:23:10.589392+00:00
-- url     : https://prove2.me/theorems/4b3a7dbe-3be7-5637-b349-c76fccd5cb48
-- title:
--   Strong NP-completeness of fixed-seed single-query covering
-- statement:
--   Open candidate. A random source consists of finitely many indivisible positive rational seed probabilities, explicitly specified with a common denominator and summing to one. Inputs have either no marked coordinate or exactly one. Each fixed seed deterministically queries at most one coordinate, and no extra randomness or false-positive output is allowed. The question is whether every single-mark input has miss probability at most the specified rational β. Equivalently, assign each seed to one coordinate or to no query so that each coordinate receives probability at least 1−β. The candidate states NP-completeness for both the self-delimiting binary input language and its all-numeric-fields-unary version, the latter expressing strong NP-completeness. This concerns only the auxiliary finite-seed model; it is not an NEXP circuit lower bound or an originality claim.
-- source:
--   P03:320, event P03:v2:20261129T123730Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_7a.hex_00.Def_Def_FixedSeedCoveringStrongNP

theorem FixedSeedCoveringStrongNP.fixed_seed_strong_np_complete : FixedSeedCoveringStrongNP.FullClaim := by sorry
