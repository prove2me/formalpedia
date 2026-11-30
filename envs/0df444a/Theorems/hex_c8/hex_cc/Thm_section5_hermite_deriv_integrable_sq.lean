-- Prove2me | Theorems.hex_c8.hex_cc.Thm_section5_hermite_deriv_integrable_sq
-- name    : section5_hermite_deriv_integrable_sq
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:08:38.783306+00:00
-- url     : https://prove2.me/theorems/c8cc7a78-a103-482c-a0cd-265699cee622
-- title:
--   Square integrability of the derivative of a finite Hermite series
-- statement:
--   Write $\phi(x)=(2\pi)^{-1/2}e^{-x^2/2}$ and $\psi_k(x)=\sqrt{\phi(x)}H_k(x)/\sqrt{k!}$, where $H_k$ is the probabilists' Hermite polynomial. For $D\ge0$ and $c_0,\ldots,c_{D-1}\in\mathbb R$, put $F_c(x)=\sum_{k=0}^{D-1}c_k\psi_k(x)$. The explicitly represented derivative $F'_c=\frac12\sum_{k=0}^{D-1}c_k(\sqrt{k}\,\psi_{k-1}-\sqrt{k+1}\,\psi_{k+1})$ has integrable square:
--
--   $$
--   \int_{\mathbb R}|F'_c(x)|^2\,dx<\infty.
--   $$
--
--   The lowering term for $k=0$ is zero.
--
--   This ensures derivative-energy integrals of finite Hermite expansions are well defined.
-- source:
--   Original auxiliary result supporting Section 5 of https://arxiv.org/html/2609.40331v3; not asserted to be a separately numbered result of the paper. Exact local source: Solutions/Section5HermiteWavefunctions.lean, section5_hermite_deriv_integrable_sq, lines 198–218.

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
set_option autoImplicit false
open MeasureTheory Aux_w_53_hermite

theorem section5_hermite_deriv_integrable_sq {D : ℕ} (c : Fin D → ℝ) :
    Integrable (fun x => (section5_hermite_series_deriv c x)^2) := by sorry
