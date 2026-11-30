-- Prove2me | Theorems.hex_bc.hex_15.Thm_LevelTowerAlt_Sg_logdet_psh
-- name    : LevelTowerAlt.Sg.logdet_psh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:53:09.166054+00:00
-- url     : https://prove2.me/theorems/bc150ad3-a8a8-5b7b-a60b-b46f0918cc65
-- title:
--   Sg: logdet psh
-- statement:
--   The Sg construction uses the logdet psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L215-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L215-L256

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

theorem LevelTowerAlt.Sg.logdet_psh (hU : IsOpen U) (hP : MS ℂ U P) (hK : K.det ≠ 0) (hH : ∀ t ∈ U, (H t).PosDef)
    (he : ∀ t ∈ U, P t * H t * (P t)ᴴ - (P t * H t * (P t)ᴴ)ᵀ = K) {k : ℕ}
    {u : (Fin n → ℂ) → Matrix (Fin k) (Fin g) ℂ} (hu : MS ℂ U u)
    (hli : ∀ t ∈ U, LinearIndependent ℂ (u t).row) :
    IsPsh U fun t => log (u t * H t * (u t)ᴴ).det.re := by sorry
