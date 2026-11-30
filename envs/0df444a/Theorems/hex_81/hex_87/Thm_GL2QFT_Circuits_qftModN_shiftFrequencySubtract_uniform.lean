-- Prove2me | Theorems.hex_81.hex_87.Thm_GL2QFT_Circuits_qftModN_shiftFrequencySubtract_uniform
-- name    : GL2QFT.Circuits.qftModN_shiftFrequencySubtract_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:14:07.829297+00:00
-- url     : https://prove2.me/theorems/8187abd7-8327-5906-b81e-f22c7bcd8a00
-- title:
--   Coherent subtraction of the frequency of a cyclic shift eigenstate
-- statement:
--   With positive-sign normalized Fourier states $|F_x\rangle=N^{-1/2}\sum_z e^{2\pi i xz/N}|z\rangle$, uniformly implement $|a\rangle|F_x\rangle\mapsto |F_x\rangle|a-x\rangle$ for any positive polynomial-width modulus $N$. Both registers use ordinary binary residue encoding. The map on a superposition includes all clean ancillary wires in its operator-norm guarantee. A construction estimates the eigenphase of the negative cyclic shift, subtracts the rounded frequency modulo $N$, reverses estimation, and swaps registers.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026; R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1 (Fourier-state preparation and coherent label erasure).

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_shiftFrequencySubtract_uniform
    {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) :
    UniformlyImplementsOn P
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => Matrix.of fun (p' p : ZMod (N D) × ZMod (N D)) =>
        qftModMat (N D) p'.1 (p.1 - p'.2) * star (qftModMat (N D) p.2 (p.1 - p'.2))) := by sorry

end Circuits
end GL2QFT
