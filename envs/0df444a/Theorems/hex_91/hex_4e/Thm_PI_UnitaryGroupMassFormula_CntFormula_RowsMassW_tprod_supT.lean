-- Prove2me | Theorems.hex_91.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_tprod_supT
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.tprod_supT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:45.392185+00:00
-- url     : https://prove2.me/theorems/914eb958-4a52-5a3b-b1dc-525bca995c60
-- title:
--   Rows Mass W: tprod sup T
-- statement:
--   The Rows Mass W construction uses the tprod sup T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L46-L56

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
variable {F : Type} [Field F] [NumberField F]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.tprod_supT {T : ℕ} (hT : 0 < T) (g : Ideal (𝓞 F) → ℝ) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, (if ((T : ℕ) : 𝓞 F) ∈ 𝔭.1 then g 𝔭.1 else 1)) =
      ∏ P ∈ (nfT F T).toFinset, g P := by sorry
