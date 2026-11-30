-- Prove2me | Theorems.hex_83.hex_be.Thm_CompanionTheory_D_Upq_ModEx_modD_of_mem
-- name    : CompanionTheory.D.Upq.ModEx.modD_of_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:50:52.643306+00:00
-- url     : https://prove2.me/theorems/83be639b-6f6f-47fb-9c2e-f5490c41b276
-- title:
--   Mod Ex: mod D of mem
-- statement:
--   The Mod Ex construction uses the mod D of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/ModExists.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/ModExists.lean#L192-L193

import Mathlib
import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Matrix TopologicalSpace
open scoped ENNReal NNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.ModEx
open PI PI.QuotSetU.UnitaryGroupMassFormula
variable {m : ℕ}
variable {G : Set (Matrix (Fin m) (Fin m) ℂ)} {hG : IsMatGroup G}

theorem CompanionTheory.D.Upq.ModEx.modD_of_mem {x : (Matrix (Fin m) (Fin m) ℂ)} (hx : x ∈ G) :
    modD hG x = (modularCharacterFun (MG.mk hG x hx) : ℝ) := by sorry
