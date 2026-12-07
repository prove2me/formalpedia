-- Prove2me | Theorems.hex_9b.hex_98.Thm_GlobalTheory_ThK_KernelLineLeft_exists_deriv_pure
-- name    : GlobalTheory.ThK.KernelLineLeft.exists_deriv_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:23.58774+00:00
-- url     : https://prove2.me/theorems/9b98f433-cced-5838-9077-bf3e02601c61
-- title:
--   Kernel Line Left: exists deriv pure
-- statement:
--   The Kernel Line Left construction uses the exists deriv pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeAlongLine.lean#L31-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeAlongLine.lean#L31-L73

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLine
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
open Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.KernelLineLeft

theorem GlobalTheory.ThK.KernelLineLeft.exists_deriv_pure (hP : GlobalTheory.FunPr.Hypotheses₂) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (M : Model σ Y W) (ψ : AddChar (AF F) ℂ)
    (χY χW : Chr F E) (om : Rep σ Y W) (hψ : IsStd ψ) (hM : M.IsGood ψ) (hw : M.IsWeil ψ χY χW om)
    {γ : Multiplicative ℝ →* UA σ Y.J} (hγ : γ ∈ Lines σ Y) (f : SInf F (Fin n × Fin d))
    (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (hSB : ∀ v, φ v ∈ GlobalTheory.WeilM.SB _)
    (hvac : ∀ᶠ v in Filter.cofinite, φ v = M.vac v)
    (l : ((Fin n × Fin d → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ (GlobalTheory.WeilM.adeleClass F).adm (Fin n × Fin d))
    (p : UA σ Y.J × UA σ W.J) :
    pure f φ ∈ GlobalTheory.WeilM.schA F (Fin n × Fin d) ∧ ∃ Ψ' ∈ GlobalTheory.WeilM.schA F (Fin n × Fin d),
      (∀ y, HasDerivAt (fun t : ℝ => om (γ (Multiplicative.ofAdd t), 1) (pure f φ) y) (Ψ' y) 0) ∧
      HasDerivAt (fun t : ℝ => l (om p (om (γ (Multiplicative.ofAdd t), 1) (pure f φ)))) (l (om p Ψ')) 0 := by sorry
