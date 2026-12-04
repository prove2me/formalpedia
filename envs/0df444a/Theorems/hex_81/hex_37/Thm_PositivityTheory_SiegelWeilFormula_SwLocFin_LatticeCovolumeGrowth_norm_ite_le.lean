-- Prove2me | Theorems.hex_81.hex_37.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_norm_ite_le
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.norm_ite_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:10.601664+00:00
-- url     : https://prove2.me/theorems/813732b6-4562-53db-a02f-1d3211fc98cf
-- title:
--   Lattice Covolume Growth: norm ite le
-- statement:
--   The Lattice Covolume Growth construction uses the norm ite le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L18-L19

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin
open scoped TensorProduct Matrix ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.norm_ite_le (b : Bool) : ‖(if b then (1 : Fv F v) else 0)‖ ≤ 1 := by sorry
