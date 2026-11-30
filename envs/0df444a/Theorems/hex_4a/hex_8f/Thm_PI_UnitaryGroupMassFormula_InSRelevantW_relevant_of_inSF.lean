-- Prove2me | Theorems.hex_4a.hex_8f.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_relevant_of_inSF
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.relevant_of_inSF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:26.969126+00:00
-- url     : https://prove2.me/theorems/4a8f7206-7025-5075-9799-f884fe425727
-- title:
--   In SRelevant W: relevant of in SF
-- statement:
--   The In SRelevant W construction uses the relevant of in SF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L142-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L142-L154

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.InSRelevantW.relevant_of_inSF (K : Type) [Field K] [Algebra K E] {T T' : E} {F : LFlag S r T}
    {F' : LFlag S r T'} (h : InSF F F') : Relevant K F.fl F'.fl := by sorry
