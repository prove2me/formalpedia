-- Prove2me | Theorems.hex_a7.hex_4a.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_BesselPeriodFreeData_level_pred
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.level_pred
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:27.248697+00:00
-- url     : https://prove2.me/theorems/a74aa179-8d60-574d-9ffc-8c6118f6f6ac
-- title:
--   Bessel Period Free Data: level pred
-- statement:
--   The Bessel Period Free Data construction uses the level pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L37-L45

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.level_pred {X : ℕ → Type} [∀ j, MeasurableSpace (X j)] (α : ∀ j, Measure (X j)) (n : ℕ)
    (f : (∀ j, X j) → ℂ) (j : ℕ) (hj : j + 1 ≤ n) (x : ∀ j, X j) :
    level α n f j x = ∫ t, level α n f (j + 1) (Function.update x (j + 1) t) ∂(α (j + 1)) := by sorry
