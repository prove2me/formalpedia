-- Prove2me | Theorems.hex_aa.hex_18.Thm_GL2QFT_Circuits_totalA_nonhard_stage1_pre_uniform
-- name    : GL2QFT.Circuits.totalA_nonhard_stage1_pre_uniform
-- status  : Open
-- author  : @dmitry
-- created : 2026-11-29T23:05:26.42938+00:00
-- url     : https://prove2.me/theorems/aa186a45-47ac-53ba-a5fe-551b63ddad50
-- title:
--   Uniform polynomial-size pre-routing copy-out for non-hard TotalA Stage 1
-- statement:
--   Over all finite fields of odd characteristic ($2 < q$), a uniform polynomial-size Clifford+T reversible circuit preserves the non-hard `TotalA` input register $x$ encoded by `inCodeA` while copying out into ancilla registers the Case A equality indicator, the phase bit $\omega$, the $D$-gate argument pair `dgateArg`, and the initial non-hard output register $y_{\mathrm{base}}$.
--
--   This isolates the first copy-out pass of `totalA_nonhard_stage1_uniform` for modular verification.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Section 6

import Definitions.hex_4c.hex_35.Def_GL2QFT_Uniform
import Definitions.hex_a4.hex_b7.Def_GL2QFT_Supplement_TotalA
import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_97.hex_09.Def_GL2QFT_Circuits_NonHardStages

open GL2QFT GL2QFT.Supplement.TotalA GL2QFT.Circuits QAlgorithms
open Classical

namespace GL2QFT
namespace Circuits

theorem totalA_nonhard_stage1_pre_uniform :
    GL2QFT.UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegNonHard D) => inCodeA D x.1)
      (fun D (x : InRegNonHard D) =>
        let isCaseA : Bool := match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), .inl _ => decide (α = β)
          | _, _ => false
        let dgateArg : D.Lab × Option D.Lab := match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), .inr γ => if β.val < α.val then (γ, some β) else (0, none)
          | .inr γ, .inl (α, β) => if β.val < α.val then (γ, some α) else (0, none)
          | _, _ => (0, none)
        let baseIrr : D.Irr := match x.1.1.1, x.1.1.2.2.2 with
          | .inl (α, β), _ =>
            if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
            else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩)) else .inr (.inl α)
          | .inr _, .inl (α, β) =>
            if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
            else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩)) else .inr (.inl α)
          | .inr γ, .inr _ => .inl γ
        have hnh : isHardOut D (x.1.1.1, baseIrr, x.1.1.2.2.2) = false := by
          rcases x with ⟨⟨⟨l, κ, ω, lt⟩, _⟩, hn⟩
          cases l <;> cases lt <;> simp [isHardIn, isHardOut] at hn ⊢
        let yBase : OutRegNonHard D := ⟨(x.1.1.1, baseIrr, x.1.1.2.2.2), hnh⟩
        appendCode (fun y : InRegNonHard D => inCodeA D y.1)
          (appendCode (boolAppCode fun x : Qubits 1 => x)
            (appendCode D.gammaInCode fun y : OutRegNonHard D => outCodeA D y.1))
          (x, ((isCaseA, fun _ => x.1.1.2.2.1), dgateArg, yBase)))
      (fun _ => 1) := by sorry

end Circuits
end GL2QFT
