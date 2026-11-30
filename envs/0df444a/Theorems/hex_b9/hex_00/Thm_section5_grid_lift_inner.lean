-- Prove2me | Theorems.hex_b9.hex_00.Thm_section5_grid_lift_inner
-- name    : section5_grid_lift_inner
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:54:59.94413+00:00
-- url     : https://prove2.me/theorems/b90055b4-26f6-4992-bdae-5c6b34c123e5
-- title:
--   Inner-product preservation by the finite-grid lift
-- statement:
--   Let $n,M\in\mathbb N$ with $M\ge1$, $\delta=\sqrt{4\pi/M}$, and $R=M\delta/2$. For measurable $F,G:\mathbb R^n\to\mathbb C$, define the cell lifts $L_F(x)=1_{(-R,R]^n}(x)F(r_M(x))$ and $L_G$ similarly, with $r_M$ the centered coordinatewise grid rounding. Define grid vectors $v_F(j)=\sqrt{\delta^n}F(-R+\delta j)$ for $j\in\{0,\ldots,M-1\}^n$, and similarly $v_G$. Then
--
--   $$\langle L_F,L_G\rangle_{L^2(\mathbb R^n)}=\langle v_F,v_G\rangle_{\ell^2}.$$
--
--   The identity makes the cell-function and finite-register descriptions compatible as inner-product spaces.
-- source:
--   Original grid-isometry auxiliary result for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5.1. Formalization: Solutions/Section5GridIsometry.lean, lines 93–124.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_20.hex_82.Def_Section5Verified_Section5CellQuadrature
import Definitions.hex_3d.hex_4c.Def_Section5Verified_Section5GaussianSampling
import Definitions.hex_8c.hex_05.Def_Section5Verified_Section5GaussianTail
import Definitions.hex_f5.hex_66.Def_Section5Verified_Section5GridIsometry
import Definitions.hex_96.hex_7f.Def_Section5Verified_Section5MultivariateSampling
import Mathlib
import Theorems.hex_9a.hex_5a.Thm_section5_finite_grid_quadrature
set_option autoImplicit false
open MeasureTheory QuantumLTF.Example

theorem section5_grid_lift_inner (n M : ℕ) (hM : 0 < M)
    (F G : (Fin n → ℝ) → ℂ) (hF : Measurable F) (hG : Measurable G) :
    inner ℂ ((section5_grid_lift_memLp n M hM F hF).toLp (section5_grid_lift n M F))
      ((section5_grid_lift_memLp n M hM G hG).toLp (section5_grid_lift n M G)) =
      inner ℂ (section5_grid_vector n M F) (section5_grid_vector n M G) := by sorry
