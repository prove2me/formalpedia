-- Prove2me | Theorems.hex_94.hex_ab.Thm_GlobalTheory_CompanionTheory_TowerLen_isFiniteLength_of_ker_le_range
-- name    : GlobalTheory.CompanionTheory.TowerLen.isFiniteLength_of_ker_le_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:32.687422+00:00
-- url     : https://prove2.me/theorems/94ab9a04-14cd-5e3a-bc12-3f775c757d70
-- title:
--   Tower Len: is Finite Length of ker le range
-- statement:
--   The Tower Len construction uses the is Finite Length of ker le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfLseqFirst.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfLseqFirst.lean#L8-L25

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_91.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerLen

theorem GlobalTheory.CompanionTheory.TowerLen.isFiniteLength_of_ker_le_range {W : Type} [CommRing W] {A B C : Type 1}
    [AddCommGroup A] [Module W A] [AddCommGroup B] [Module W B] [AddCommGroup C] [Module W C]
    (v : A →ₗ[W] B) (f : B →ₗ[W] C) (h : LinearMap.ker f ≤ LinearMap.range v)
    (hA : IsFiniteLength W A) (hC : IsFiniteLength W C) : IsFiniteLength W B := by sorry
