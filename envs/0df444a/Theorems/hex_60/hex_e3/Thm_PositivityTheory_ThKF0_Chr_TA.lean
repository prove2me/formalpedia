-- Prove2me | Theorems.hex_60.hex_e3.Thm_PositivityTheory_ThKF0_Chr_TA
-- name    : PositivityTheory.ThKF0.Chr.TA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:14:00.227345+00:00
-- url     : https://prove2.me/theorems/60e33b99-311b-5b68-8cc9-4ccffb0ce6d8
-- title:
--   Chr: TA
-- statement:
--   The Chr construction uses the TA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L85-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetConjMulVec.lean#L85-L166

import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α α₁ β κ κ₁ : Type} [Fintype α] [DecidableEq α] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
  [Fintype κ] [Fintype κ₁] {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E}
  {JA : Matrix α α E} {JA₁ : Matrix α₁ α₁ E} {J : Matrix β β E} {ι : Matrix α α₁ E} {x y : α → E}
  {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}

theorem PositivityTheory.ThKF0.Chr.TA [TopologicalSpace R] [TopologicalSpace E] [IsModuleTopology R E] [Module.Free R E] [Module.Finite R E]
    (h : Ax C ψ) (hI : AxInt C) (hS : IsSp S) (hj : Function.Injective j) (he : IsE C ψ S j e)
    (hcard : Fintype.card α = Fintype.card α₁ + 2)
    {d : Darboux (symp c ξ JA J) κ} {d₁ : Darboux (symp c ξ JA₁ J) κ₁}
    (hrel : ∀ u z, Rel S j (d.e u) (d₁.e z) ↔ ∃ b : β → E, u = ι * z + vecMulVec x b)
    {ρ : Type} [Fintype ρ] {i : ρ → κ} (hi : Function.Injective i) (hij : ∀ k, (∃ a, i a = k) ↔ ¬ ∃ a, j a = k)
    (θ : (β → E) ≃ₗ[R] (ρ → R)) (hθ : ∀ b, S (d.e (vecMulVec y b)) = (Function.extend i (θ b) 0, 0)) {χ : Eˣ →* Circle}
    {om : UG c J →* Module.End ℂ ((κ → R) → ℂ)} {om₁ : UG c J →* Module.End ℂ ((κ₁ → R) → ℂ)}
    (hW : IsUWeilB c C ψ ξ JA J d χ om) (hW₁ : IsUWeilB c C ψ ξ JA₁ J d₁ χ om₁)
    (hch : ∀ a : UG c (dbl J) →* ℂˣ, Continuous a → (∀ (p : UG c (dbl J)) (t : GL β E),
      p.1.1 * diagCols (E := E) β = diagCols (E := E) β * t.1 → a p = 1) → a = 1)
    (g : UG c J) : ∀ φ ∈ C.sp κ, e (om g φ) = om₁ g (e φ) := by sorry
