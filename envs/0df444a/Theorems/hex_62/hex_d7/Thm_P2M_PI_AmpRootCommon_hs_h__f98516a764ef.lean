-- Prove2me | Theorems.hex_62.hex_d7.Thm_P2M_PI_AmpRootCommon_hs_h__f98516a764ef
-- name    : P2M_PI_AmpRootCommon_hs_h__f98516a764ef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:52.41822+00:00
-- url     : https://prove2.me/theorems/62d7c8c8-ee9f-596d-8d80-409ab3425eb7
-- title:
--   P2 M PI Amp Root Common hs h  f98516a764ef: P2 M PI Amp Root Common hs h  f98516a764ef
-- statement:
--   The P2 M PI Amp Root Common hs h  f98516a764ef construction uses the P2 M PI Amp Root Common hs h  f98516a764ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L32-L34

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem P2M_PI_AmpRootCommon_hs_h__f98516a764ef (i : ℕ) (hi : i < 2 * r + k + 1) : hs k r (hτ k r i) = hs k r i := by sorry

alias «PI».«AmpRootCommon».«hs_hτ» := P2M_PI_AmpRootCommon_hs_h__f98516a764ef
