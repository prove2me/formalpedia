-- Prove2me | Theorems.hex_a2.hex_7b.Thm_GlobalTheory_Mass_RowMean_resZ_bijective
-- name    : GlobalTheory.Mass.RowMean.resZ_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:09:18.275771+00:00
-- url     : https://prove2.me/theorems/a27bcb21-efe9-5c57-8ffb-002751cbcbf0
-- title:
--   Row Mean: res Z bijective
-- statement:
--   The Row Mean construction uses the res Z bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L637-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbSumFibreEquiv.lean#L637-L675

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.StabSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {T : ℕ} (hT : T.Prime) {z : V} {U : Submodule K V}
  (hz : h z z = -(T : K)) (hU : ∀ v, v ∈ U ↔ h z v = 0)
include hs hT hz

theorem GlobalTheory.Mass.RowMean.resZ_bijective : Function.Bijective (resZ h hU) := by sorry
