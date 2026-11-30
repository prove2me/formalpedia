-- Prove2me | Theorems.hex_90.hex_26.Thm_section5_multivariate_sampling_227
-- name    : section5_multivariate_sampling_227
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:20:13.893347+00:00
-- url     : https://prove2.me/theorems/90266905-f05a-4478-bd26-9b27c21e265e
-- title:
--   Multivariate Hermite sampling bound (227)
-- statement:
--   Let $n,D,M\in\mathbb N$ with $M\ge1$ and $M\ge64n^2(D+1)$. Put $\delta=\sqrt{4\pi/M}$, $R=M\delta/2$, and $r_M(x)=-R+\delta\lfloor(x+R)/\delta\rfloor$, applied coordinatewise. Let $\psi_k=\sqrt{\varphi}\,H_k/\sqrt{k!}$ be the normalized Hermite wavefunctions. For complex coefficients indexed by $a\in\{0,\ldots,D-1\}^n$ with $\sum_a|c_a|^2=1$, put $F_c(x)=\sum_ac_a\prod_i\psi_{a_i}(x_i)$. Then
--
--   $$\left(\int_{(-R,R]^n}|F_c(x)-F_c(r_M(x))|^2\,dx\right)^{1/2}\le2n\sqrt{\frac{16(D+1)}M}.$$
--
--   This is the uniform multivariate sampling estimate for finite Hermite superpositions.
-- source:
--   Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5.1 and Appendix D, Eq. (227). Formalization: Solutions/Section5MultivariateSampling.lean, lines 105–127.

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
import Definitions.hex_96.hex_7f.Def_Section5Verified_Section5MultivariateSampling
import Definitions.hex_b4.hex_47.Def_Section5Verified_Section5ProductSampling
import Mathlib
import Theorems.hex_8d.hex_b8.Thm_section5_complex_series_integral_sq
import Theorems.hex_1f.hex_6d.Thm_section5_hermite_roundCoord_error
import Theorems.hex_ec.hex_d1.Thm_section5_hybrid_linear_bound
import Theorems.hex_3f.hex_b6.Thm_section5_tensor_synthesis_error
set_option autoImplicit false
open MeasureTheory QuantumLTF.Example Aux_w_53_hermite

theorem section5_multivariate_sampling_227 (n D M : ℕ) (hM : 0 < M)
    (hsize : 64*(n:ℝ)^2*(D+1) ≤ M) (c : (Fin n → Fin D) → ℂ)
    (hc : ∑ a, ‖c a‖^2 = 1) :
    Real.sqrt (∫ x : Fin n → ℝ,
      ‖(∑ a, c a*∏ i, section5_complex_wave D (a i) (x i))-
        (∑ a, c a*∏ i, section5_complex_wave D (a i) (roundCoord M (x i)))‖^2
      ∂(Measure.pi (fun _ : Fin n => section5_window_measure M))) ≤
        2*n*Real.sqrt (16*(D+1)/M) := by sorry
