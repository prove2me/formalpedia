-- Prove2me | Theorems.hex_51.hex_89.Thm_GL2QFT_Circuits_totalA_nonhard_stage1_uniform
-- name    : GL2QFT.Circuits.totalA_nonhard_stage1_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:45:56.848633+00:00
-- url     : https://prove2.me/theorems/5189c2d0-17c4-5928-ae80-df100222f1d8
-- title:
--   Uniform reversible phase-tagged input routing for the non-hard block of totalA
-- statement:
--   For $q > 2$, a uniform polynomial-size Clifford+T reversible circuit embeds the non-hard input register into the intermediate `(isCaseA, ω, dgateArg, yBase)` register while applying the conditional $(-1)$ phase controlled by `phaseBit`.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_nonhard_stage1_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegNonHard D) => inCodeA D x.1)
      (fun D => appendCode (boolAppCode (fun x : Qubits 1 => x))
        (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1)))
      (fun D => Matrix.of fun (z : (Bool × Qubits 1) × ((D.Lab × Option D.Lab) × OutRegNonHard D)) (x : InRegNonHard D) =>
        let inDiagLab : Option D.Lab :=
          match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), _ => if α = β then some α else none
          | .inr _, .inl (α, β) => if α = β then some α else none
          | .inr _, .inr _ => none
        let phaseBit : Bool :=
          match inDiagLab with
          | some α => decide (D.p ≠ 2) && α.val.testBit 0 && x.1.1.2.2.1
          | none => false
        let isCaseA : Bool :=
          match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), .inl _ => decide (α = β)
          | _, _ => false
        let dgateArg : D.Lab × Option D.Lab :=
          match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), .inr γ => if β.val < α.val then (γ, some β) else (0, none)
          | .inr γ, .inl (α, β) => if β.val < α.val then (γ, some α) else (0, none)
          | _, _ => (0, none)
        let baseIrr : D.Irr :=
          match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), _ =>
              if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
              else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
              else .inr (.inl α)
          | .inr _, .inl (α, β) =>
              if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
              else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
              else .inr (.inl α)
          | .inr γ, .inr _ => .inl γ
        let yBase : OutRegNonHard D := ⟨(x.1.1.1, baseIrr, x.1.1.2.2.2), x.2⟩
        if z = ((isCaseA, fun _ => x.1.1.2.2.1), (dgateArg, yBase)) then
          (if phaseBit then (-1 : ℂ) else 1)
        else 0) := by sorry

end Circuits
end GL2QFT
