-- Prove2me | Theorems.hex_4b.hex_00.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_coefX_add_low
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.coefX_add_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:27.105454+00:00
-- url     : https://prove2.me/theorems/4b007810-9f2a-5f84-a8ae-7f1cc7556a2d
-- title:
--   In SRelevant W: coef X add low
-- statement:
--   The In SRelevant W construction uses the coef X add low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L69-L72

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

theorem PI.UnitaryGroupMassFormula.InSRelevantW.coefX_add_low {T : E} (G : FlagG S r T) (i : Fin r) {a b : S.V} (ha : a ∈ G.Xa (i.val + 1))
    (hb : b ∈ G.Xa i.val) : G.coefX (a + b) i = G.coefX a i := by sorry
