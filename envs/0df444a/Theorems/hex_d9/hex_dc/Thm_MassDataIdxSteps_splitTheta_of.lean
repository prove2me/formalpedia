-- Prove2me | Theorems.hex_d9.hex_dc.Thm_MassDataIdxSteps_splitTheta_of
-- name    : MassDataIdxSteps.splitTheta_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:07.483052+00:00
-- url     : https://prove2.me/theorems/d9dc7a85-348d-5b1c-aa1c-354b220fc535
-- title:
--   Mass Data Idx Steps: split Theta of
-- statement:
--   The Mass Data Idx Steps construction uses the split Theta of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L60-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean#L60-L76

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting

theorem MassDataIdxSteps.splitTheta_of {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) (h : EmbP X p) :
    ∃ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ := by sorry
