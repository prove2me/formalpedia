-- Prove2me | Theorems.hex_9d.hex_a7.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_algebraMap_cone_ring
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.algebraMap_cone_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:57.993137+00:00
-- url     : https://prove2.me/theorems/9da7a772-5c69-5fef-a239-c78abd61136a
-- title:
--   Surjection Onto H4: algebra Map cone ring
-- statement:
--   The Surjection Onto H4 construction uses the algebra Map cone ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L203-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L203-L203

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.algebraMap_cone_ring (S : Finset (Fin d)) (b : Bp K n d) : algebraMap (Bp K n d) (R0 K n d S) b = poly n K S b := by sorry
