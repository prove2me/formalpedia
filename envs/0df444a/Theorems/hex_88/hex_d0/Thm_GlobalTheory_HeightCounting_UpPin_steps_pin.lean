-- Prove2me | Theorems.hex_88.hex_d0.Thm_GlobalTheory_HeightCounting_UpPin_steps_pin
-- name    : GlobalTheory.HeightCounting.UpPin.steps_pin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:07:26.595276+00:00
-- url     : https://prove2.me/theorems/88d060f9-2c49-5c63-acce-9ad482310b7f
-- title:
--   Up Pin: steps pin
-- statement:
--   The Up Pin construction uses the steps pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepsPin.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepsPin.lean#L14-L42

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_fa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepsPin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.UpPin

theorem GlobalTheory.HeightCounting.UpPin.steps_pin : ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ∀ cDep : ℝ, (SettingsFormsExistList hL cDep → SettingsFormsExist hL) ∧ (SeriesExistList hL cDep → SeriesExist hL) ∧
    (ModuliPointsExistList hL cDep → SB2 hL) ∧ (StepW Start HasBare → SA hL → SMt → SRat hL → SCusp hL → SettingsFormsExistList hL cDep → SeriesExistList hL cDep →
      ModuliPointsExistList hL cDep → SC hL → SFinl hL cDep → ∀ (S : SExt) (Γ : GeoP), StepW Start (Has3 (prmR (NEl hL cDep) S Γ).s)) := by sorry
