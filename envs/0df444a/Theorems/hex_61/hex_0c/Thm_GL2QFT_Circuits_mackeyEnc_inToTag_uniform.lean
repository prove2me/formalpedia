-- Prove2me | Theorems.hex_61.hex_0c.Thm_GL2QFT_Circuits_mackeyEnc_inToTag_uniform
-- name    : GL2QFT.Circuits.mackeyEnc_inToTag_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T21:12:37.640099+00:00
-- url     : https://prove2.me/theorems/610c8fe2-ec0e-5b28-981f-e60f4fb322df
-- title:
--   Uniform polynomial-size extraction of matrix entries and zero-entry flag for GL(2, F_q)
-- statement:
--   A uniform polynomial-size Clifford+T isometry maps each group element $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}(2, \mathbb{F}_q)$ encoded via `D.inCode` to the indicator bit $\mathbf{1}_{c \ne 0}$ paired with four tagged $\mathbb{F}_q$ registers $(a, b, c, d)$:
--   $$|g\rangle \longmapsto |\mathbf{1}_{c \ne 0}, a, b, c, d\rangle.$$
--
--   This separates entry decoding and bottom-left zero detection from the reversible Bruhat coordinate arithmetic in `mackeyEnc_uniform`.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Section 6

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem mackeyEnc_inToTag_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => boolAppCode (fun p : D.Fq × (D.Fq × (D.Fq × D.Fq)) =>
        appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (appendCode (fun b : D.Fq => D.tagCode (.inl b))
            (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))) p))
      (fun D => Matrix.of fun (y : Bool × (D.Fq × (D.Fq × (D.Fq × D.Fq)))) (g : D.G) =>
        if y = (decide ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 ≠ 0),
            ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0,
              ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1,
                ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0, (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1))))
        then 1 else 0) := by sorry

end Circuits
end GL2QFT
