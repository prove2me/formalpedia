-- Prove2me | Theorems.hex_b6.hex_91.Thm_GL2QFT_Circuits_branchInputLiteral_select
-- name    : GL2QFT.Circuits.branchInputLiteral_select
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T07:34:43.930578+00:00
-- url     : https://prove2.me/theorems/b69141cd-1a78-5062-a55c-2b90c8c61383
-- title:
--   Reversible binary-literal selection and register reordering
-- statement:
--   Reorder the input label and tagged field register, compare the latter with one explicit binary literal, and append one of two explicit literal words. All decisions and bit patterns are specified using natural arithmetic and bit equality. Implement this transformation with clean ancillas, a polynomial gate count and a polynomial-time circuit printer. A reversible construction can compare against the literal by toggling mismatching control polarities, computing their conjunction, writing the XOR of the two output patterns under the resulting flag, and reversing the test.
-- source:
--   Quantum Fourier transform toolbox, arXiv:2608.28573, repeated-root input phase. Elementary prime-field arithmetic and the polynomial-basis encoding of GL2QFT.FieldData.

import Definitions.hex_82.hex_06.Def_GL2QFT_Circuits_BranchInputOperands
open Classical GL2QFT GL2QFT.Circuits QAlgorithms

theorem GL2QFT.Circuits.branchInputLiteral_select :
    UniformlyImplementsOn (fun D => 2 < D.q) gammaFqCode
      (fun D (p : D.Lab × D.Fq) =>
        let literal := fun n : ℕ => packNat (D.r+1) D.labW fun j => if j.val=1 then n else 0
        let quarter := if D.p % 4 = 3 then (D.p+1)/4 else (3*D.p+1)/4
        let tcode := D.tagCode (.inl p.2)
        Fin.append tcode (Fin.append (zmodCode D.labW (D.q-1) p.1)
          (if D.p ≠ 2 ∧ tcode = literal quarter then literal ((D.p+1)/2) else literal 1)))
      (fun _ => 1) := by sorry
