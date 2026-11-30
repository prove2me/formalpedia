-- Prove2me | Theorems.hex_84.hex_43.Thm_GL2QFT_Circuits_qftModN_sk_rot_zrot_poly
-- name    : GL2QFT.Circuits.qftModN_sk_rot_zrot_poly
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T21:02:53.665131+00:00
-- url     : https://prove2.me/theorems/84431e41-f0a8-58bd-ab71-a0f9fda11aad
-- title:
--   Polynomial-time Clifford+T Solovay-Kitaev compilation of QFT_N Z-rotation gates
-- statement:
--   For integers $W, k, N$ with $1 \le N \le 2^W$, a polynomial-time TM2 machine computes 1-qubit Clifford+T sequences $c_\phi, c_{\mathrm{fix}}$ and $\mathrm{rotCircs}(j)$ for $0 \le j \le 2W + 2k + 13$ approximating the corresponding diagonal $Z$-rotation matrices to precision $\varepsilon_{\mathrm{SK}}$ sufficient for the $\mathrm{QFT}_N$ error budget $(1/2)^{k+1}$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_sk_rot_zrot_poly :
    ∃ (f : Str → Str) (C : ℕ), PolyTimeComputable f ∧
      ∀ (W k N : ℕ), 1 ≤ N → N ≤ 2 ^ W →
        ∃ (c_phi c_fix : List (Instr 1)) (rotCircs : ℕ → List (Instr 1)),
          let t := 2 * W + 2 * k + 12
          let b := W + k + 10
          let H := 2 * W + 3 * k + 30
          let k_sk := 2 * W + 3 * k + 20
          let ε_sk : ℝ := 28 / (2 : ℝ) ^ H + (1 / 2 : ℝ) ^ (k_sk + 8)
          let m := Nat.clog 2 (4 * N) - 2
          let M : ℝ := (2 ^ m : ℕ)
          f (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
            encCirc ([c_phi, c_fix] ++ (List.range (t + 2)).map rotCircs) ∧
          c_phi.length ≤ C * (W + k + C) ^ 4 ∧
          c_fix.length ≤ C * (W + k + C) ^ 4 ∧
          (∀ j ≤ t + 1, (rotCircs j).length ≤ C * (W + k + C) ^ 4) ∧
          (2 * (t : ℝ) ^ 2 + 2 * (b : ℝ) + 5) * ε_sk ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ∧
          (∀ j ≤ t + 1, Implements (circUnitary (rotCircs j)) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.cos (Real.pi / (2 : ℝ) ^ j) : ℂ) + (Real.sin (Real.pi / (2 : ℝ) ^ j) : ℂ) * Complex.I else (Real.cos (Real.pi / (2 : ℝ) ^ j) : ℂ) - (Real.sin (Real.pi / (2 : ℝ) ^ j) : ℂ) * Complex.I) else 0) ε_sk) ∧
          Implements (circUnitary c_phi) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) + (Real.sqrt (M / (4 * N)) : ℂ) * Complex.I else (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) - (Real.sqrt (M / (4 * N)) : ℂ) * Complex.I) else 0) ε_sk ∧
          Implements (circUnitary c_fix) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (-Real.sqrt (M / (4 * N)) : ℂ) + (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) * Complex.I else (-Real.sqrt (M / (4 * N)) : ℂ) - (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) * Complex.I) else 0) ε_sk := by sorry

end Circuits
end GL2QFT
