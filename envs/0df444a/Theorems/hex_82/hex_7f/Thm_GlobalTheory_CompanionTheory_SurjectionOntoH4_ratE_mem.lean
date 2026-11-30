-- Prove2me | Theorems.hex_82.hex_7f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ratE_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.ratE_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:30.701657+00:00
-- url     : https://prove2.me/theorems/827f57e5-c9e6-5d72-8a30-b5243f397439
-- title:
--   Surjection Onto H4: rat E mem
-- statement:
--   The Surjection Onto H4 construction uses the rat E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L226-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L226-L234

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.ratE_mem {S : Finset (Fin d)} {k : Fin d} (hk : k ∈ S) (j : Fin d) : ratE k j ∈ (cone S : AddSubmonoid (Gam n d)) := by sorry
