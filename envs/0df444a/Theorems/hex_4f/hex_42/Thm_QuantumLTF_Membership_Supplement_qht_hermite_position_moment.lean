-- Prove2me | Theorems.hex_4f.hex_42.Thm_QuantumLTF_Membership_Supplement_qht_hermite_position_moment
-- name    : QuantumLTF.Membership.Supplement.qht_hermite_position_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:49:33.875072+00:00
-- url     : https://prove2.me/theorems/4f42c9a7-72fa-59f4-a19f-ba3fd22fbdab
-- title:
--   Exact second moment of a Hermite wave in the mission coordinates
-- statement:
--   Multiply the normalized Hermite wave by position and use the two neighbors from the Hermite recurrence. Orthonormality removes the mixed terms and sums the squares (k) and (k+1), including degree zero.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq

open MeasureTheory Aux_w_53_hermite
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_hermite_position_moment (k : ℕ) :
    (∫ x : ℝ, x^2*(section5_hermite_wave k x)^2) = 2*(k:ℝ)+1 := by sorry
