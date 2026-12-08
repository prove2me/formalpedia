-- Prove2me | Theorems.hex_ce.hex_1b.Thm_GlobalTheory_ShiftDecayA_shift_decay_of_model
-- name    : GlobalTheory.ShiftDecayA.shift_decay_of_model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:53:51.334002+00:00
-- url     : https://prove2.me/theorems/ce1ba4e3-c005-55e0-95da-df6cc45183bf
-- title:
--   Shift Decay A: shift decay of model
-- statement:
--   The Shift Decay A construction uses the shift decay of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationFirst.lean#L87-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationFirst.lean#L87-L152

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqual
import Definitions.hex_82.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationFirst
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ShiftDecayA
open GlobalTheory.ThK.LemF GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic GlobalTheory.ConeArchB GlobalTheory.ConeArchA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ShiftDecayA.shift_decay_of_model {B : Base F E} {b a' : ℕ} {G : Geo σ (b + 2) a'} {G₁ : Geo σ b a'}
    {H : Plane E (b + 2) b} {H' : Plane E (b + 2 + a') (b + a')} (hC : CfgA B G G₁ H H')
    (hB : B.IsGood σ) (hG : G.IsGood B) (hM₁ : G₁.M.IsGood B.ψ)
    {e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')} (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e)
    {ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a'))}
    (hei : ∀ f, e (pure f G.M.vac) = pure (ei f) G₁.M.vac)
    {T : Type} (f : T → SInf F (Fin (b + 2) × Fin (b + 2 + a')))
    (hf : ∀ p : Seminorm ℂ (SInf F (Fin (b + 2) × Fin (b + 2 + a'))), Continuous p → ∃ C : ℝ, ∀ t, p (f t) ≤ C)
    (p : Seminorm ℂ (SInf F (Fin b × Fin (b + a')))) (hp : Continuous p) (N : ℕ) :
    ∃ C : ℝ, ∀ t (l : (AE F E)ˣ), p (ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l))) (f t))) ≤
      C / (1 + ∑ w, ‖piInf (B.emb w) (l : AE F E)‖) ^ N := by sorry
