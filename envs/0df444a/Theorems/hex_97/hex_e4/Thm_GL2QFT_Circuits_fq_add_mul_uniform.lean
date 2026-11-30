-- Prove2me | Theorems.hex_97.hex_e4.Thm_GL2QFT_Circuits_fq_add_mul_uniform
-- name    : GL2QFT.Circuits.fq_add_mul_uniform
-- status  : Open
-- author  : @dmitry
-- created : 2026-11-29T21:12:37.256182+00:00
-- url     : https://prove2.me/theorems/97e46f39-7e4b-5787-9c05-c8cd5ed6746c
-- title:
--   Uniform polynomial-size reversible finite-field addition, multiply-add, and register swaps
-- statement:
--   Uniform polynomial-size Clifford+T circuits implement reversible finite-field operations over tagged $\mathbb{F}_q$ registers for all field instances $D$:
--   $$(a, b) \mapsto (a, b + a), \qquad (a, b, c) \mapsto (a, b, c + ab),$$
--   together with adjacent register swaps on 2-, 3-, and 4-register tuples.
--
--   This provides reusable arithmetic and routing building blocks for reversible finite-field matrix computations such as the Mackey group encoding.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Section 6

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem fq_add_mul_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => permMat fun p : D.Fq × D.Fq => (p.1, p.2 + p.1)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b)) (fun c : D.Fq => D.tagCode (.inl c))))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b)) (fun c : D.Fq => D.tagCode (.inl c))))
      (fun D => permMat fun p : D.Fq × (D.Fq × D.Fq) => (p.1, (p.2.1, p.2.2 + p.1 * p.2.1))) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => permMat fun p : D.Fq × D.Fq => (p.2, p.1)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b)) (fun c : D.Fq => D.tagCode (.inl c))))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b)) (fun c : D.Fq => D.tagCode (.inl c))))
      (fun D => permMat fun p : D.Fq × (D.Fq × D.Fq) => (p.2.1, (p.1, p.2.2))) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b))
          (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b))
          (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))))
      (fun D => permMat fun p : D.Fq × (D.Fq × (D.Fq × D.Fq)) => (p.2.1, (p.1, p.2.2))) := by sorry

end Circuits
end GL2QFT
