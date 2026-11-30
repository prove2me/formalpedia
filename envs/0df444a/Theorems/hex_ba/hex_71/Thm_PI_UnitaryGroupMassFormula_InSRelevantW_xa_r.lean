-- Prove2me | Theorems.hex_ba.hex_71.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_r
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.xa_r
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:02.54999+00:00
-- url     : https://prove2.me/theorems/ba71c5dc-8e3d-57c3-8c15-248acebe9c7e
-- title:
--   In SRelevant W: xa r
-- statement:
--   The In SRelevant W construction uses the xa r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L20-L23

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

theorem PI.UnitaryGroupMassFormula.InSRelevantW.xa_r {T : E} (G : FlagG S r T) : G.Xa r = G.X := by sorry
