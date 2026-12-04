-- Prove2me | Theorems.hex_9c.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_locFinX_of
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.locFinX_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:08.137622+00:00
-- url     : https://prove2.me/theorems/9cb002a3-1349-567f-bd9e-876c0e479836
-- title:
--   Sw Loc Fin: loc Fin X of
-- statement:
--   The Sw Loc Fin construction uses the loc Fin X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/LocFin2OfX.lean#L20-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/LocFin2OfX.lean#L20-L70

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_5c.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_DifferentiableSetIntegralFz
import Definitions.hex_05.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_LocFin2OfX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.locFinX_of (hS : ShellP) (hC : ConvP) (hD : DualP) : LocFinX := by sorry
