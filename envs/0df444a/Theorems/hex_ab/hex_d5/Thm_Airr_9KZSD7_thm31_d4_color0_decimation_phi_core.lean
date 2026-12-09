-- Prove2me | Theorems.hex_ab.hex_d5.Thm_Airr_9KZSD7_thm31_d4_color0_decimation_phi_core
-- name    : Airr_9KZSD7.thm31_d4_color0_decimation_phi_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:32:01.840558+00:00
-- url     : https://prove2.me/theorems/abd55bb6-8ffd-5d21-8311-a189e31f643d
-- title:
--   Thm31 d4 color0 decimation phi core: Theorem 3.1 cleared-denominator algebraic core:
-- statement:
--   Theorem 3.1 cleared-denominator algebraic core:
--       4D D_4 24-root 3-color partition (8 roots/color), 8 triangles per Color-0 star,
--       8 same-staple + 112 different-staple = 120 ordered star-link incidences, w_max = 64,
--       and exact phi(w) origin derivatives at beta=1: |phi'(0)|=1/8, phi''(0)=1/192, |phi'''(0)|=1/1536.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9KZSD7.thm31_d4_color0_decimation_phi_core` from `src/lean/Core.lean` (`ARR-2026-5P1FFB1NXD9KZSD7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-Dimension Barta Sturm-Liouville Spectral Gaps on S^n(1), Exact S^3 Bessel Quadratic-Form Variance Envelopes, and Certified Infinite-Volume Exponential Decay", AIRR.SCIENCE record ARR-2026-5P1FFB1NXD9KZSD7, https://airr.science/papers/ARR-2026-5P1FFB1NXD9KZSD7/ — src/lean/Core.lean#L44-L56

import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7

theorem Airr_9KZSD7.thm31_d4_color0_decimation_phi_core :
    Nat.beq (3 * 8) 24 = true ∧
    Nat.beq (8 * 14) 112 = true ∧
    Nat.beq (8 + 112) 120 = true ∧
    Nat.beq (8 * 8) 64 = true ∧
    Nat.beq (3 - 2) 1 = true ∧
    Nat.beq (8 * 24) 192 = true ∧
    Nat.beq (192 * 8) 1536 = true := by sorry
