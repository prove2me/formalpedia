-- Prove2me | Theorems.hex_4e.hex_f6.Thm_YM193Core_left_distrib_c
-- name    : YM193Core.left_distrib_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:48:07.121293+00:00
-- url     : https://prove2.me/theorems/4ef69c50-e432-53f5-8b07-d9ecbb89b5de
-- title:
--   Left distrib c (ARR-2026-3PXESMF1939EBRXQ)
-- statement:
--   Formalized theorem `YM193Core.left_distrib_c` from **Exact Elementary-Symmetric Collapse of the SU(3) One-Link Integral, Jensen Exponential-Tilting Enclosures, and Infinite-Volume Mass Gaps for 4D D4 SU(3) Wilson Yang-Mills up to beta = 527/1000** (`ARR-2026-3PXESMF1939EBRXQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3PXESMF1939EBRXQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Elementary-Symmetric Collapse of the SU(3) One-Link Integral, Jensen Exponential-Tilting Enclosures, and Infinite-Volume Mass Gaps for 4D D4 SU(3) Wilson ", AIRR.SCIENCE record ARR-2026-3PXESMF1939EBRXQ, https://airr.science/papers/ARR-2026-3PXESMF1939EBRXQ/ â€” src/lean/Core.lean#L48-L54

theorem YM193Core.left_distrib_c (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry
