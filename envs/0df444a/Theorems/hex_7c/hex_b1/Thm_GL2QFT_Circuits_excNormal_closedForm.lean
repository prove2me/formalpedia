-- Prove2me | Theorems.hex_7c.hex_b1.Thm_GL2QFT_Circuits_excNormal_closedForm
-- name    : GL2QFT.Circuits.excNormal_closedForm
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:09:27.160381+00:00
-- url     : https://prove2.me/theorems/7cb1f035-0e61-5bca-b868-0f22a61f148f
-- title:
--   Exceptional Householder coefficients as real magnitudes and parity signs
-- statement:
--   For every root $2\alpha=\gamma$, the entry of the normalized exceptional vector on every extended output label is exactly the product of its explicit nonnegative magnitude and its parity sign. This includes cuspidal rows, where a Gauss sum over the quadratic extension reduces to the value of a character on a trace-zero line.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional target columns and prepare–reflect–unprepare. The closed-form reduction additionally applies the trace-fibre argument for multiplicative characters of a quadratic extension that restrict trivially to the base field, building on dmitry’s proved GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.excNormal_closedForm (D : FieldData) (hq : 2 < D.q) (γ α : D.Lab) (ha : 2*α=γ) (o : Out D) :
    normal D γ α o = (columnSign D α o : ℂ)*(columnWeight D γ α o : ℂ) := by sorry
