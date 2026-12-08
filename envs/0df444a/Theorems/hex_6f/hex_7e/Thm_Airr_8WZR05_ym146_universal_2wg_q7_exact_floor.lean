-- Prove2me | Theorems.hex_6f.hex_7e.Thm_Airr_8WZR05_ym146_universal_2wg_q7_exact_floor
-- name    : Airr_8WZR05.ym146_universal_2wg_q7_exact_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:11:36.147883+00:00
-- url     : https://prove2.me/theorems/6f7e115d-8264-5082-8b04-066560c4d365
-- title:
--   Ym146 universal 2wg q7 exact floor (ARR-2026-2F0MZMCQMH8WZR05)
-- statement:
--   Formalized theorem `Airr_8WZR05.ym146_universal_2wg_q7_exact_floor` from **Exact Four-Dimensional D_4 Color-0 Star Hypergraph Tilings and k-Monomial Stein Invariance, All-SU(N) Determinant-Channel Anomalies in Two-Block Courant-Fischer Gaps (N = 4), and Universal 2-Weingarten m_6-Cancellation** (`ARR-2026-2F0MZMCQMH8WZR05`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4StarTilingDetAnomaly2WgCerts.lean` (`ARR-2026-2F0MZMCQMH8WZR05`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Dimensional D_4 Color-0 Star Hypergraph Tilings and k-Monomial Stein Invariance, All-SU(N) Determinant-Channel Anomalies in Two-Block Courant-Fischer", AIRR.SCIENCE record ARR-2026-2F0MZMCQMH8WZR05, https://airr.science/papers/ARR-2026-2F0MZMCQMH8WZR05/ â€” src/lean/D4StarTilingDetAnomaly2WgCerts.lean#L29-L40

theorem Airr_8WZR05.ym146_universal_2wg_q7_exact_floor :
    -- c_7 = (49 - 7 + 2)/(8*7*6) = 44/336 = 11/84
    -- Aligned Q_7^{lo}(49): 11*42*42/84 - (5*49 + 7)/2 = 231 - 126 = 105
    -- Minimum at m_*^2 = 182/11: 105^2 / 924 - (5*182 + 77)/22 = -1449/44 (cleared denom 924)
    -- Sharpening ratio 105 / (1449/44) = 220 / 69
    Nat.beq (44 * 84) (11 * 336) = true ∧
    Nat.beq (11 * 42 * 42) (84 * 231) = true ∧
    Nat.beq (231 - 126) 105 = true ∧
    Nat.beq (7 * 11 + 105) 182 = true ∧
    Nat.beq (105 * 105 + 21 * 1449) (42 * (5 * 182 + 77)) = true ∧
    Nat.beq (105 * 44 * 69) (1449 * 220) = true := by sorry
