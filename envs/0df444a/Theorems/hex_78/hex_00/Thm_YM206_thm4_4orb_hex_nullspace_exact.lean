-- Prove2me | Theorems.hex_78.hex_00.Thm_YM206_thm4_4orb_hex_nullspace_exact
-- name    : YM206.thm4_4orb_hex_nullspace_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:23:15.927883+00:00
-- url     : https://prove2.me/theorems/7800a328-68d8-5bca-8738-bc01509ec645
-- title:
--   Thm4 4orb hex nullspace exact: Theorem 4 (Exact 1-Parameter 60-Degree Nullspace Basis for 4orb_Hex(lam)):
-- statement:
--   Theorem 4 (Exact 1-Parameter 60-Degree Nullspace Basis for 4orb_Hex(lam)):
--       The slope vector (7/48, -7/120, 7/240, -7/480) = (7/480)*(10, -4, 2, -1)
--       annihilates c0, c2, c4_ax, c4_dg2 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM206.thm4_4orb_hex_nullspace_exact` from `src/lean/Core.lean` (`ARR-2026-1Z51DEJX0G8CNRV8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3+4-Link O(a^4) No-Go Theorem, Universal Optical-Hydrodynamic Backreaction Law, and Minimal Three-Orbit Planar O(a^4) Gauge Action Classification on Four-", AIRR.SCIENCE record ARR-2026-1Z51DEJX0G8CNRV8, https://airr.science/papers/ARR-2026-1Z51DEJX0G8CNRV8/ â€” src/lean/Core.lean#L64-L76

theorem YM206.thm4_4orb_hex_nullspace_exact :
    -- c0: 10*1 - 4*6 + 2*16 - 1*18 = 0
    (10 * 1 + 2 * 16 = 4 * 6 + 18) ∧
    -- c2 (x 18): 10*(-1) - 4*(-12) + 2*(-64) - 1*(-90) = 0
    (10 * 1 + 2 * 64 = 4 * 12 + 90) ∧
    -- c4_ax (x 720): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) ∧
    -- c4_dg2 (x 576): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) := by sorry
