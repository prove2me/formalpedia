-- Prove2me | Theorems.hex_a5.hex_29.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_M_nat_smul
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.M_nat_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:54:59.762766+00:00
-- url     : https://prove2.me/theorems/a5296324-97e4-5951-9a72-25d39374e2f9
-- title:
--   Rows Mass W: M nat smul
-- statement:
--   The Rows Mass W construction uses the M nat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L81-L83

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_94.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralHeckeForms
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
import Theorems.hex_d4.hex_25.Thm_UpperTheory_Reformulated_B_IntegralHeckeForms_M_nat_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (f : Fin D.R.rS → (VS D).V)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.M_nat_smul (M : Submodule (𝓞 D.host.E) (WbQ D F0)) (hsp : Submodule.span D.host.E (M : Set (WbQ D F0)) = ⊤)
    (m : WbQ D F0) : ∃ k : ℕ, k ≠ 0 ∧ (k : 𝓞 D.host.E) • m ∈ M := by sorry
