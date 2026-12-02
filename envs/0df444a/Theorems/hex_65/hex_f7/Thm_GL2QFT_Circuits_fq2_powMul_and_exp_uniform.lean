-- Prove2me | Theorems.hex_65.hex_f7.Thm_GL2QFT_Circuits_fq2_powMul_and_exp_uniform
-- name    : GL2QFT.Circuits.fq2_powMul_and_exp_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T18:20:52.559608+00:00
-- url     : https://prove2.me/theorems/65f7a872-a1a3-589d-b72a-a3e4cfb4f1c2
-- title:
--   Uniform reversible power-product and exponentiation uncomputation circuits over F_{q^2}
-- statement:
--   Uniform polynomial-size Clifford+T reversible circuits over $\mathbb{F}_{q^2}$ implementing $(z, u, v) \mapsto (z, u, v, h^u z^v)$ and $(z, d) \mapsto (z - h^d, d)$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.1 and Appendix B

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem fq2_powMul_and_exp_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fq2Code D)
        (appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1))))
      (fun D => appendCode
        (appendCode (fq2Code D)
          (appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1))))
        (fq2Code D))
      (fun D => permMat fun p : D.Fq2 × (D.Lab2 × D.Lab2) => (p, D.h ^ p.2.1.val * p.1 ^ p.2.2.val)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fq2Code D) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => appendCode (fq2Code D) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => permMat fun p : D.Fq2 × D.Lab2 => (p.1 - D.h ^ p.2.val, p.2)) := by sorry

end Circuits
end GL2QFT
