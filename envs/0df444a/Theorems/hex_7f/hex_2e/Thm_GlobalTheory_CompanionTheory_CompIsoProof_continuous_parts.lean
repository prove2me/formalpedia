-- Prove2me | Theorems.hex_7f.hex_2e.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_parts
-- name    : GlobalTheory.CompanionTheory.CompIsoProof.continuous_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:22.185994+00:00
-- url     : https://prove2.me/theorems/7f2e53cf-0b4d-5732-9b65-33136ba274bb
-- title:
--   Comp Iso Proof: continuous parts
-- statement:
--   The Comp Iso Proof construction uses the continuous parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L99-L101

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
variable [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.CompIsoProof.continuous_parts : Continuous (parts : GA E a → _) := by sorry
