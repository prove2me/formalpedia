-- Prove2me | Theorems.hex_50.hex_2d.Thm_GL2QFT_Circuits_totalA_nonhard_stage23_uniform
-- name    : GL2QFT.Circuits.totalA_nonhard_stage23_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:45:56.268221+00:00
-- url     : https://prove2.me/theorems/502d05b7-c4a3-5d8b-8fdd-d254e08ab49e
-- title:
--   Uniform middle quantum stage combining U_q and Dgate on non-hard PostDom
-- statement:
--   For $q > 2$, there is a uniform polynomial-size Clifford+T circuit implementing the middle quantum stage $\mathrm{frameMat}(\mathrm{frameMatRight}(\mathrm{subMat}(\mathrm{Dgate}_D))) \cdot \mathrm{frameMatRight}(\mathrm{ctrlMat}_1(U_q))$ on the non-hard intermediate register.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_nonhard_stage23_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D =>
        let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
        let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
        let Uq : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
          match i 0, j 0 with
          | false, false => c | false, true => -s | true, false => s | true, true => c
        frameMat (frameMatRight (subMat (Dgate D))) * frameMatRight (ctrlMat 1 Uq)) := by sorry

end Circuits
end GL2QFT
