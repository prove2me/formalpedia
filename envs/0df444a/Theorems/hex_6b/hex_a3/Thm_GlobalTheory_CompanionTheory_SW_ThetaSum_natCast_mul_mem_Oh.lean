-- Prove2me | Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_natCast_mul_mem_Oh
-- name    : GlobalTheory.CompanionTheory.SW.ThetaSum.natCast_mul_mem_Oh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:15:17.477489+00:00
-- url     : https://prove2.me/theorems/6ba375df-6126-5be9-b4b3-8ee282a4fbb6
-- title:
--   Theta Sum: nat Cast mul mem Oh
-- statement:
--   The Theta Sum construction uses the nat Cast mul mem Oh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L288-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L288-L299

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_54.hex_92.Thm_GlobalTheory_CompanionTheory_SW_Core_AfTop_natCast_mul_mem_Oh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.ThetaSum.natCast_mul_mem_Oh (n : ℕ) {z : A F} (hz : z ∈ Oh F) : (n : A F) * z ∈ Oh F := by sorry
