-- Prove2me | Theorems.hex_5b.hex_3a.Thm_LevelTowerAlt_Sg_local_frame
-- name    : LevelTowerAlt.Sg.local_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:37.839133+00:00
-- url     : https://prove2.me/theorems/5b3a2ddf-c63e-5e8e-8604-69f358b1fb65
-- title:
--   Sg: local frame
-- statement:
--   The Sg construction uses the local frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L199-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L199-L213

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
variable {P : (Fin n → ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}

theorem LevelTowerAlt.Sg.local_frame (hU : IsOpen U) (hP : MS ℂ U P) (hK : K.det ≠ 0)
    (he : ∀ t ∈ U, P t * H t * (P t)ᴴ - (P t * H t * (P t)ᴴ)ᵀ = K) {t0 : Fin n → ℂ} (ht0 : t0 ∈ U) :
    ∃ (V : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ),
      IsOpen V ∧ t0 ∈ V ∧ V ⊆ U ∧ MS ℂ V G ∧ G t0 = 1 ∧ (∀ t ∈ V, G t * C * P t = 1) ∧ C * K * Cᴴ = H t0 := by sorry
