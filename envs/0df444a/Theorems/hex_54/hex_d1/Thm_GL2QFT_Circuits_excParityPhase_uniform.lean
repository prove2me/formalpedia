-- Prove2me | Theorems.hex_54.hex_d1.Thm_GL2QFT_Circuits_excParityPhase_uniform
-- name    : GL2QFT.Circuits.excParityPhase_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:09:47.246674+00:00
-- url     : https://prove2.me/theorems/54d1c058-810d-469e-a085-628901cc6a7a
-- title:
--   Coherent parity phases on occupied exceptional rows
-- statement:
--   Implement a uniform diagonal unitary on the full extended workspace. For a physical output label with nonzero exceptional weight, give it the sign specified by its exponent and representation family. The condition applies to the occupied root in one carry slot. All phases on the ambient register have unit modulus.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional target columns and prepare–reflect–unprepare. The closed-form reduction additionally applies the trace-fibre argument for multiplicative characters of a quadratic extension that restrict trivially to the base field, building on dmitry’s proved GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.excParityPhase_uniform (b : Bool) (c : ℕ) :
    ∃ s : ∀ D : FieldData, D.Lab → Suffix D c → ℂ,
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (fun γ => Matrix.diagonal (s D γ))) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab) (z : Suffix D c), star (s D γ z)*s D γ z=1) ∧
      ∀ (D : FieldData) (_ : 2 < D.q) (γ α : D.Lab), 2*α=γ → slot D α=b → ∀ o : Out D, columnWeight D γ α o ≠ 0 →
        s D γ (physical D c γ o) = (columnSign D α o : ℂ) := by sorry
