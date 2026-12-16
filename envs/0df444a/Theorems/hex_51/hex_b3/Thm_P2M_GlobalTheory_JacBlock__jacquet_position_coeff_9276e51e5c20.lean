-- Prove2me | Theorems.hex_51.hex_b3.Thm_P2M_GlobalTheory_JacBlock__jacquet_position_coeff_9276e51e5c20
-- name    : P2M_GlobalTheory_JacBlock__jacquet_position_coeff_9276e51e5c20
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:22:21.035355+00:00
-- url     : https://prove2.me/theorems/51b3e466-3a6d-58df-9889-13c8ce2b6406
-- title:
--   P2 M Global Theory Jac Block  jacquet position coeff 9276e51e5c20: P2 M Global Theory Jac Block  jacquet position coeff 9276e51e5c20
-- statement:
--   The P2 M Global Theory Jac Block  jacquet position coeff 9276e51e5c20 construction uses the P2 M Global Theory Jac Block  jacquet position coeff 9276e51e5c20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalLatticeTheta.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalLatticeTheta.lean#L19-L61

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_16.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwinerStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalInducedStatement
import Definitions.hex_a1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDimStatement
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalLatticeTheta
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacBlock₂
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_GlobalTheory_JacBlock__jacquet_position_coeff_9276e51e5c20 : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → ∀ Λ : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ℂ, (∀ z ∈ augAt om' v, Λ z = 0) → (∀ n ∈ unip σ G.W H', n ∈ UAt σ G.W (evFin F v) → ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (1, n)) φ φ₁ → Λ φ₁ = Λ φ) → ∀ ψ ∈ SB (Fin a' × Fin (a + a') → Fv F v), ∃ p q : ℂ, ∀ (x : (w.adicCompletion E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → ∀ ψ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Acts (evFin F v) (om' (1, m)) ψ ψ₁ → Λ ψ₁ = p * ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) + q * ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) := by sorry

alias «GlobalTheory».«JacBlock₂».«jacquet_position_coeff» := P2M_GlobalTheory_JacBlock__jacquet_position_coeff_9276e51e5c20
