-- Prove2me | Theorems.hex_8d.hex_ee.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowWeightPf_autLz_sub
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf.autLz_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:03:26.908865+00:00
-- url     : https://prove2.me/theorems/8dee13b0-25e8-5f63-85d5-c154bc79d4fd
-- title:
--   Row Weight Pf: aut Lz sub
-- statement:
--   The Row Weight Pf construction uses the aut Lz sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabilizerSymmMapsOrthogonal.lean#L178-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabilizerSymmMapsOrthogonal.lean#L178-L216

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf.autLz_sub (Λ : Submodule (𝓞 D.host.E) (VS D).V) (φ : WbQ D F0 → WbQ D F0) (hφ : φ ∈ autLz D F0 Λ) :
    φ ∈ (fun σ : WbQ D F0 ≃ₗ[D.host.E] WbQ D F0 => (σ : WbQ D F0 → WbQ D F0)) ''
      stabZ (hWb D F0) (zbar D F0) (Mof D F0 Λ) := by sorry
