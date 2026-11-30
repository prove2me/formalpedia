-- Prove2me | Theorems.hex_8d.hex_b8.Thm_section5_complex_series_integral_sq
-- name    : section5_complex_series_integral_sq
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:09:41.598816+00:00
-- url     : https://prove2.me/theorems/8db87dbd-c812-54fc-800a-38da5988834b
-- title:
--   Parseval identity for a finite complex Hermite expansion
-- statement:
--   Write $\phi(x)=(2\pi)^{-1/2}e^{-x^2/2}$ and $\psi_k(x)=\sqrt{\phi(x)}H_k(x)/\sqrt{k!}$, where $H_k$ is the probabilists' Hermite polynomial. For every natural number $D$ and coefficients $c_0,\ldots,c_{D-1}\in\mathbb C$,
--
--   $$
--   \int_{\mathbb R}\left|\sum_{k=0}^{D-1}c_k\psi_k(x)\right|^2\,dx=\sum_{k=0}^{D-1}|c_k|^2.
--   $$
--
--   This identifies the squared continuous norm of a finite Hermite expansion with the squared coefficient norm.
-- source:
--   Original auxiliary result supporting Section 5 of https://arxiv.org/html/2609.40331v3; not asserted to be a separately numbered result of the paper. Exact local source: Solutions/Section5MultivariateSampling.lean, section5_complex_series_integral_sq, lines 29–45.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Mathlib
import Theorems.hex_c7.hex_13.Thm_section5_wave_sum_integrable_product
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral
set_option autoImplicit false
open MeasureTheory QuantumLTF.Example Aux_w_53_hermite

theorem section5_complex_series_integral_sq {D : ℕ} (c : Fin D → ℂ) :
    (∫ x : ℝ, ‖section5_complex_hermite_series c x‖^2) = ∑ k, ‖c k‖^2 := by sorry
