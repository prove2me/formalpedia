-- Prove2me | Theorems.hex_9b.hex_de.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_BesselPeriodFreeData_level_top
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.level_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:20:05.293521+00:00
-- url     : https://prove2.me/theorems/9bde8cf9-bd11-5f5c-9f5a-ca988bc7767c
-- title:
--   Bessel Period Free Data: level top
-- statement:
--   The Bessel Period Free Data construction uses the level top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L33-L35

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

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.level_top {X : ℕ → Type} [∀ j, MeasurableSpace (X j)] (α : ∀ j, Measure (X j)) (n : ℕ)
    (f : (∀ j, X j) → ℂ) : level α n f n = f := by sorry
