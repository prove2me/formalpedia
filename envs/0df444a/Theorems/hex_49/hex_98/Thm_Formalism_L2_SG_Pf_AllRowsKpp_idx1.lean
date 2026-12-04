-- Prove2me | Theorems.hex_49.hex_98.Thm_Formalism_L2_SG_Pf_AllRowsKpp_idx1
-- name    : Formalism.L2.SG.Pf.AllRowsKpp.idx1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:41.19317+00:00
-- url     : https://prove2.me/theorems/499866a0-529b-57fb-9d66-bdc01e4e8731
-- title:
--   All Rows Kpp: idx1
-- statement:
--   The All Rows Kpp construction uses the idx1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L178-L181

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
variable {X}

theorem Formalism.L2.SG.Pf.AllRowsKpp.idx1 (hS : Function.Surjective (rhoX X)) :
    (KgSub X).relIndex (KSub X.B.I) = Fintype.card (G0g D.nd) := by sorry
