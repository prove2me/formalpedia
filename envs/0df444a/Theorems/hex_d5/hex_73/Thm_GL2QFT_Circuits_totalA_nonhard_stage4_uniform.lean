-- Prove2me | Theorems.hex_d5.hex_73.Thm_GL2QFT_Circuits_totalA_nonhard_stage4_uniform
-- name    : GL2QFT.Circuits.totalA_nonhard_stage4_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:45:56.415152+00:00
-- url     : https://prove2.me/theorems/d573629b-0af3-5cad-9166-b8d8c3ec895a
-- title:
--   Uniform reversible output-side routing map for the non-hard block of totalA
-- statement:
--   For $q > 2$, a uniform polynomial-size Clifford+T reversible circuit implements the injective forward output-routing map from `OutRegNonHard D` into the intermediate register, whose adjoint uncomputes the ancillas to yield the non-hard output stage.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_nonhard_stage4_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (y : OutRegNonHard D) => outCodeA D y.1)
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D => permMat fun y : OutRegNonHard D =>
        let isCaseA : Bool :=
          match y.1.1, y.1.2.2 with
          | .inl (α, β), .inl _ => decide (α = β)
          | _, _ => false
        let isCaseADet : Bool :=
          match y.1.1, y.1.2.1, y.1.2.2 with
          | .inl (α, β), .inl α', .inl _ => decide (α = β ∧ α' = α)
          | _, _, _ => false
        let bBit : Bool := if isCaseA then isCaseADet else decide (y.1.1 ≠ y.1.2.2)
        let dgateArg : D.Lab × Option D.Lab :=
          match y.1.1, y.1.2.2 with
          | .inl (α, β), .inr γ => if β.val < α.val then (γ, some β) else (0, none)
          | .inr γ, .inl (α, β) => if β.val < α.val then (γ, some α) else (0, none)
          | _, _ => (0, none)
        let yBaseIrr : D.Irr :=
          if isCaseADet then
            match y.1.1 with
            | .inl (α, _) => .inr (.inl α)
            | _ => y.1.2.1
          else y.1.2.1
        let yBase : OutRegNonHard D := ⟨(y.1.1, yBaseIrr, y.1.2.2), y.2⟩
        ((isCaseA, fun _ => bBit), (dgateArg, yBase))) := by sorry

end Circuits
end GL2QFT
