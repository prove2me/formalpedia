-- Prove2me | Theorems.hex_5c.hex_9b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_res_toR
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.res_toR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:39.497455+00:00
-- url     : https://prove2.me/theorems/5c9b9547-9c06-5b76-9174-80d862c933d1
-- title:
--   Surjection Onto H4: res to R
-- statement:
--   The Surjection Onto H4 construction uses the res to R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L370-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L370-L371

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
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {n d : ℕ} (C : ChartRings K A n d)

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.res_toR {S T : Finset (Fin d)} (h : S ⊆ T) (c : A) : C.res h (toR C S c) = toR C T c := by sorry
