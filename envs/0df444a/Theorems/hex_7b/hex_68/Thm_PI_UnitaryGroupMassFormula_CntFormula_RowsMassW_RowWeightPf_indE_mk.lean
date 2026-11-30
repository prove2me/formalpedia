-- Prove2me | Theorems.hex_7b.hex_68.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowWeightPf_indE_mk
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf.indE_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:03:40.553757+00:00
-- url     : https://prove2.me/theorems/7b68ce45-6eaf-5690-9d88-57bdad01a461
-- title:
--   Row Weight Pf: ind E mk
-- statement:
--   The Row Weight Pf construction uses the ind E mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabilizerSymmMapsOrthogonal.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabilizerSymmMapsOrthogonal.lean#L175-L176

import Mathlib
import Definitions.hex_13.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsSE
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf.indE_mk {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) (a : perpS (VS D) F0.X) :
    indE hγ (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨γ a, stabilizer_maps_orthogonal hγ a.2⟩ := by sorry
