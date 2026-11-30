-- Prove2me | Theorems.hex_73.hex_52.Thm_MassDataMassesW_Abs_meas_smul_set
-- name    : MassDataMassesW.Abs.meas_smul_set
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:09.992026+00:00
-- url     : https://prove2.me/theorems/73520079-eba0-5ee8-b73e-1a944ad72883
-- title:
--   Abs: meas smul set
-- statement:
--   The Abs construction uses the meas smul set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L25-L30

import Mathlib
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_b7.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
open MassDataMassesW MassDataMassesW.Abs
variable {G Gf : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [Group Gf] [MeasurableSpace Gf] [MeasurableMul Gf]

theorem MassDataMassesW.Abs.meas_smul_set {s : Set Gf} (hs : MeasurableSet s) (x : Gf) : MeasurableSet (x • s) := by sorry
