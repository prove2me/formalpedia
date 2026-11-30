-- Prove2me | Theorems.hex_b6.hex_88.Thm_GL2QFT_Circuits_fq_inv_uniform
-- name    : GL2QFT.Circuits.fq_inv_uniform
-- status  : Open
-- author  : @dmitry
-- created : 2026-11-29T21:12:36.91524+00:00
-- url     : https://prove2.me/theorems/b688f11f-648b-581c-9441-6e16a43e95e6
-- title:
--   Uniform polynomial-size reversible finite-field inversion and division
-- statement:
--   Uniform polynomial-size Clifford+T circuits implement reversible finite-field division and inversion over tagged $\mathbb{F}_q$ registers:
--   $$(a, b) \mapsto \bigl(a, \text{if } a = 0 \text{ then } b \text{ else } b \cdot a^{-1}\bigr), \qquad a \mapsto a^{-1},$$
--   using the field convention $0^{-1} = 0$.
--
--   These primitives encapsulate Fermat powering and Montgomery-style inversion for uniform reversible group arithmetic over $\mathbb{F}_q$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Section 6

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem fq_inv_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun b : D.Fq => D.tagCode (.inl b)))
      (fun D => permMat fun p : D.Fq × D.Fq => (p.1, if p.1 = 0 then p.2 else p.2 * p.1⁻¹)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D (a : D.Fq) => D.tagCode (.inl a))
      (fun D (a : D.Fq) => D.tagCode (.inl a))
      (fun D => permMat fun a : D.Fq => a⁻¹) := by sorry

end Circuits
end GL2QFT
