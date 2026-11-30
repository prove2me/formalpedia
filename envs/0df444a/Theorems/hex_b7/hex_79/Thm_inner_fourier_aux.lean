-- Prove2me | Theorems.hex_b7.hex_79.Thm_inner_fourier_aux
-- name    : inner_fourier_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:55.903388+00:00
-- url     : https://prove2.me/theorems/b77978ee-c623-52b4-8f91-c5e09de721f7
-- title:
--   inner fourier aux: inner fourier aux
-- statement:
--   For real-valued `ψ`, conjugating the inverse Fourier transform gives the Fourier transform.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3829-L3831
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3829-L3831

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem inner_fourier_aux (f g : Lp ℂ 2 (volume : Measure ℂ)) : ⟪f, 𝓕 g⟫_ℂ = ⟪𝓕⁻ f, g⟫_ℂ := by sorry
