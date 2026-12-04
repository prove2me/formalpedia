-- Prove2me | Theorems.hex_8b.hex_15.Thm_P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:07.427125+00:00
-- url     : https://prove2.me/theorems/8b15cf50-0512-5117-89fe-b010f90a8a48
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   1eb3e8d9f578: P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   1eb3e8d9f578
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   1eb3e8d9f578 construction uses the P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   1eb3e8d9f578 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HolomorphicTheta/ContinuousWeightFactor.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HolomorphicTheta/ContinuousWeightFactor.lean#L82-L83

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578 : Continuous fun M : M2 n => M.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Holtb».«continuous_toBlocks₂₁» := P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___1eb3e8d9f578
