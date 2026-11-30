-- Prove2me | Theorems.hex_6d.hex_02.Thm_GL2QFT_Circuits_totalA_nonhard_entry
-- name    : GL2QFT.Circuits.totalA_nonhard_entry
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T20:45:55.502992+00:00
-- url     : https://prove2.me/theorems/6d026a44-12db-52e0-bf34-ed25a9d9de69
-- title:
--   Closed-form entry formula for the non-hard block of totalA
-- statement:
--   For $q > 2$, every matrix entry of the non-hard submatrix of $\mathrm{totalA}(D)$ factors into a sign factor $(\pm 1)$, a diagonal $2\times 2$ orthogonal rotation $U_q$ on matching character pairs, and a scalar diagonal entry of `Dgate D`.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_nonhard_entry (D : FieldData) (hq : 2 < D.q) (y : OutRegNonHard D) (x : InRegNonHard D) :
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
    let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
    let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
    let Uq : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
      match i 0, j 0 with
      | false, false => c | false, true => -s | true, false => s | true, true => c
    (totalA D).submatrix Subtype.val Subtype.val y x =
      if y.1.1 = x.1.1.1 ∧ y.1.2.2 = x.1.1.2.2.2 then
        (if phaseBit then (-1 : ℂ) else 1) *
          (if isCaseA then
            (match y.1.2.1 with
            | .inr (.inl α) => if x.1.1.1 = .inl (α, α) then Uq (fun _ => false) (fun _ => x.1.1.2.2.1) else 0
            | .inl α => if x.1.1.1 = .inl (α, α) then Uq (fun _ => true) (fun _ => x.1.1.2.2.1) else 0
            | _ => 0)
          else
            if y.1.2.1 = baseIrr then
              (Dgate D dgateArg.1) dgateArg.2 dgateArg.2
            else 0)
      else 0 := by sorry

end Circuits
end GL2QFT
