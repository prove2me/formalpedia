-- Prove2me | Theorems.hex_c5.hex_4a.Thm_GL2QFT_Circuits_fq_powMul_and_exp_uniform
-- name    : GL2QFT.Circuits.fq_powMul_and_exp_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T18:20:53.121438+00:00
-- url     : https://prove2.me/theorems/c54a48ba-e7b4-5b40-81c3-f6f3d13aa8cb
-- title:
--   Uniform reversible power-product and exponentiation uncomputation circuits over F_q
-- statement:
--   Uniform polynomial-size Clifford+T reversible circuits over $\mathbb{F}_q$ implementing $(a, u, v) \mapsto (a, u, v, g^u a^v)$ and $(a, d) \mapsto (a - g^d, d)$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem fq_powMul_and_exp_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (zmodCode D.labW (D.q - 1)) (zmodCode D.labW (D.q - 1))))
      (fun D => appendCode
        (appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (appendCode (zmodCode D.labW (D.q - 1)) (zmodCode D.labW (D.q - 1))))
        (fun a : D.Fq => D.tagCode (.inl a)))
      (fun D => permMat fun p : D.Fq × (D.Lab × D.Lab) => (p, D.gen ^ p.2.1.val * p.1 ^ p.2.2.val)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (zmodCode D.labW (D.q - 1)))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (zmodCode D.labW (D.q - 1)))
      (fun D => permMat fun p : D.Fq × D.Lab => (p.1 - D.gen ^ p.2.val, p.2)) := by sorry

end Circuits
end GL2QFT
