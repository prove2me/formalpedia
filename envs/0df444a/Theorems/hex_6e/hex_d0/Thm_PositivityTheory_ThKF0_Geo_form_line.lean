-- Prove2me | Theorems.hex_6e.hex_d0.Thm_PositivityTheory_ThKF0_Geo_form_line
-- name    : PositivityTheory.ThKF0.Geo.form_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:10.691882+00:00
-- url     : https://prove2.me/theorems/6ed09575-f5fd-5d44-9d7e-3830cad57a75
-- title:
--   Geo: form line
-- statement:
--   The Geo construction uses the form line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/GeoCore.lean#L184-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/GeoCore.lean#L184-L197

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_b3.hex_67.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_02.hex_29.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoCore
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Geo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}

theorem PositivityTheory.ThKF0.Geo.form_line (h : LagLine) {M : Model σ X W} {M₁ : Model σ X₁ W₁} {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Matrix (Fin n) (Fin d) (AE F E))}
    (hL : HasLag M M₁ ψ ι ι' I) (l l' : Fn F n d →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm (Fin n × Fin d))
    (hl' : l' ∈ (adeleClass F).adm (Fin n × Fin d))
    (hI : ∀ u ∈ I, ∀ Φ ∈ schA F (Fin n × Fin d), l (M.co.rho ψ u Φ) = l Φ ∧ l' (M.co.rho ψ u Φ) = l' Φ)
    (hz : ∀ z : Matrix (Fin n₁) (Fin d₁) (AE F E), (M₁.co.e z).1 = 0 → ∀ Φ ∈ schA F (Fin n × Fin d),
      l (M.co.rho ψ (incM F ι * z * (incM F ι')ᵀ) Φ) = l Φ ∧ l' (M.co.rho ψ (incM F ι * z * (incM F ι')ᵀ) Φ) = l' Φ)
    (h0 : ∃ Φ ∈ schA F (Fin n × Fin d), l' Φ ≠ 0) : ∃ c : ℂ, ∀ Φ ∈ schA F (Fin n × Fin d), l Φ = c * l' Φ := by sorry
