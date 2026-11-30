-- Prove2me | Theorems.hex_d0.hex_40.Thm_CompanionTheory_D_Upq_ModEx_exists_modular_function
-- name    : CompanionTheory.D.Upq.ModEx.exists_modular_function
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:42:23.579496+00:00
-- url     : https://prove2.me/theorems/d0402059-e105-4caf-98db-85d8a0799968
-- title:
--   Mod Ex: exists modular function
-- statement:
--   The Mod Ex construction uses the exists modular function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/ModExists.lean#L243-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/ModExists.lean#L243-L244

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

theorem CompanionTheory.D.Upq.ModEx.exists_modular_function : PI.QuotSetU.UnitaryGroupMassFormula.ModExists := by sorry
