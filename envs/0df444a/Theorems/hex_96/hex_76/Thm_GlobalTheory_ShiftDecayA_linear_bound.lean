-- Prove2me | Theorems.hex_96.hex_76.Thm_GlobalTheory_ShiftDecayA_linear_bound
-- name    : GlobalTheory.ShiftDecayA.linear_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:50:09.830064+00:00
-- url     : https://prove2.me/theorems/9676c6ad-c09f-54ef-b9c1-07cf9fc01794
-- title:
--   Shift Decay A: linear bound
-- statement:
--   The Shift Decay A construction uses the linear bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationFirst.lean#L21-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationFirst.lean#L21-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqual
import Definitions.hex_82.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationFirst
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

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

theorem GlobalTheory.ShiftDecayA.linear_bound {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {ι : Type} (L : ι → SchwartzMap V ℂ →ₗ[ℂ] SchwartzMap V' ℂ) (w : ι → ℝ) (p : Seminorm ℂ (SchwartzMap V' ℂ))
    (hb : ∀ f : ℕ → SchwartzMap V ℂ, (∀ q : Seminorm ℂ (SchwartzMap V ℂ), Continuous q → ∃ C : ℝ, ∀ t, q (f t) ≤ C) →
      ∃ C : ℝ, ∀ t i, w i * p (L i (f t)) ≤ C) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ h i, w i * p (L i h) ≤ C * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by sorry
