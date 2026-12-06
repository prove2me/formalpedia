-- Prove2me | Theorems.hex_b8.hex_15.Thm_GlobalTheory_LiftCentral_exists_rat_heis_center
-- name    : GlobalTheory.LiftCentral.exists_rat_heis_center
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:26.587353+00:00
-- url     : https://prove2.me/theorems/b815cfdc-e9c2-5cc7-ae7f-108274fac0e7
-- title:
--   Lift Central: exists rat heis center
-- statement:
--   The Lift Central construction uses the exists rat heis center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L167-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L167-L192

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LiftCentral.exists_rat_heis_center : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ f : E, σ f = f → ∃ γ ∈ ratU σ W.J, crd H γ = Heisenberg₂ 0 0 (inclR (F := F) (AF F) f) := by sorry
