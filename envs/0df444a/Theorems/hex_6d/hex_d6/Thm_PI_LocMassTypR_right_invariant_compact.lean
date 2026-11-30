-- Prove2me | Theorems.hex_6d.hex_d6.Thm_PI_LocMassTypR_right_invariant_compact
-- name    : PI.LocMassTypR.right_invariant_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:20.319129+00:00
-- url     : https://prove2.me/theorems/6dd613a0-ff38-58d1-8e4e-f016c026edfd
-- title:
--   Loc Mass Typ R: right invariant compact
-- statement:
--   The Loc Mass Typ R construction uses the right invariant compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/RightInvariantCompact.lean#L22-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/RightInvariantCompact.lean#L22-L66

import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Definitions.hex_e7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightInvariantCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypR
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
open PI.LocMassTypW

theorem PI.LocMassTypR.right_invariant_compact : RightK := by sorry
