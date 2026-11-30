-- Prove2me | Theorems.hex_8b.hex_f5.Thm_FockRL_fockAct1_eq
-- name    : FockRL.fockAct1_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:29:18.206688+00:00
-- url     : https://prove2.me/theorems/8bf58c6b-06ab-49cb-87bb-b3a7dfed0cfe
-- title:
--   Fock RL: fock Act1 eq
-- statement:
--   The Fock RL construction uses the fock Act1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockRaisingLowering/KroneckerMapOneRightNeZero.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockRaisingLowering/KroneckerMapOneRightNeZero.lean#L52-L54

import Mathlib
import Definitions.hex_8e.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_SameSign
import Definitions.hex_e5.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_KroneckerMapOneRightNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open FockRL

theorem FockRL.fockAct1_eq (p q r s : ℕ) (Z : FockH1Action.Mat p q) : FockH1Action.fockAct1 p q r s Z =
    FockH1Action.omAct p q r s (Matrix.kroneckerMap (fun x y : ℂ => x * y) Z (1 : FockH1Action.Mat r s)) := by sorry
