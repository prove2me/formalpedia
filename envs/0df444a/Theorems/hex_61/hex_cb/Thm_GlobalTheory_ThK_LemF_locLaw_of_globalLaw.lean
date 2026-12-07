-- Prove2me | Theorems.hex_61.hex_cb.Thm_GlobalTheory_ThK_LemF_locLaw_of_globalLaw
-- name    : GlobalTheory.ThK.LemF.locLaw_of_globalLaw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:50:52.650932+00:00
-- url     : https://prove2.me/theorems/61cbd3d7-f3e7-551c-9a64-9fbee7747985
-- title:
--   Lem F: loc Law of global Law
-- statement:
--   The Lem F construction uses the loc Law of global Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartOperatorCompatible.lean#L15-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartOperatorCompatible.lean#L15-L89

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped Classical

theorem GlobalTheory.ThK.LemF.locLaw_of_globalLaw : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (ψ : AddChar (AF F) ℂ) (n d n₁ d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
    (M : Model σ X W) (M₁ : Model σ X₁ W₁), M.IsGood ψ → M₁.IsGood ψ →
    ∀ (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) ei ev, IsLocPart M M₁ e ei ev →
    ∀ (v : Pl F) (T : Fn F n d → Fn F n d) (T₁ : Fn F n₁ d₁ → Fn F n₁ d₁),
      (∀ Φ ∈ schA F (Fin n × Fin d), e (T Φ) = T₁ (e Φ)) →
      (∀ φ ∈ SB (Fin n × Fin d → Fv F v), ∃ φ₁ ∈ SB (Fin n × Fin d → Fv F v), Acts (evFin F v) T φ φ₁) →
      (∀ φ ∈ SB (Fin n₁ × Fin d₁ → Fv F v), ∃ φ₁ ∈ SB (Fin n₁ × Fin d₁ → Fv F v), Acts (evFin F v) T₁ φ φ₁) →
      ∀ φ ∈ SB (Fin n × Fin d → Fv F v), ev v (locOp v T φ) = locOp v T₁ (ev v φ) := by sorry
