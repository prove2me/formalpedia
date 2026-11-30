-- Prove2me | Theorems.hex_48.hex_d5.Thm_GL2QFT_Circuits_qftModN_prepN_uniform
-- name    : GL2QFT.Circuits.qftModN_prepN_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:36:48.001495+00:00
-- url     : https://prove2.me/theorems/48d5c2c0-d52c-5e7a-94f7-cd7e323036b3
-- title:
--   Uniform polynomial-size state preparation of the uniform superposition over Z/NZ
-- statement:
--   Given uniformly polynomial-time computable $N(D)$ and bit-width $W(D)$ with $1 \le N(D) \le 2^{W(D)}$, a uniform polynomial-size Clifford+T circuit prepares the uniform superposition $N(D)^{-1/2} \sum_{y \in \mathbb{Z}/N(D)\mathbb{Z}} |y\rangle$ via exact one-step Grover amplitude amplification.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem qftModN_prepN_uniform
    {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) :
    UniformlyImplementsOn P (fun _ (_ : Unit) (_ : Fin 0) => false) (fun D => zmodCode (W D) (N D))
      (fun D => Matrix.of fun (_ : ZMod (N D)) (_ : Unit) => FieldData.isqrt (N D)) := by sorry

end Circuits
end GL2QFT
