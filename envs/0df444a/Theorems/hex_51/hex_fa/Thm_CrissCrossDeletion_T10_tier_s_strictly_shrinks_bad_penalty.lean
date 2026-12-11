-- Prove2me | Theorems.hex_51.hex_fa.Thm_CrissCrossDeletion_T10_tier_s_strictly_shrinks_bad_penalty
-- name    : CrissCrossDeletion.T10_tier_s_strictly_shrinks_bad_penalty
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:06.358536+00:00
-- url     : https://prove2.me/theorems/51fa18e8-83f8-52eb-97dd-ca811fba25e7
-- title:
--   T10 tier s strictly shrinks bad penalty: T10: Strict Monotonicity of Three-Tier vs Two-Tier
-- statement:
--   T10: Strict Monotonicity of Three-Tier vs Two-Tier.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T10_tier_s_strictly_shrinks_bad_penalty` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L214-L219

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T10_tier_s_strictly_shrinks_bad_penalty (mn s : Nat) (hs : 2 ≤ s) (hsmn : s < mn) :
    mn - s < (mn - 1) * s := by sorry
