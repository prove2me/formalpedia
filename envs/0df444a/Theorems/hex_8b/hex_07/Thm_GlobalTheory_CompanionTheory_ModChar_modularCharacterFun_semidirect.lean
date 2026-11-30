-- Prove2me | Theorems.hex_8b.hex_07.Thm_GlobalTheory_CompanionTheory_ModChar_modularCharacterFun_semidirect
-- name    : GlobalTheory.CompanionTheory.ModChar.modularCharacterFun_semidirect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:44:13.821084+00:00
-- url     : https://prove2.me/theorems/8b07299a-7ecd-4309-8baa-df376e2755ef
-- title:
--   Mod Char: modular Character Fun semidirect
-- statement:
--   The Mod Char construction uses the modular Character Fun semidirect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarMeasureSemidirectProductFormula.lean#L9-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarMeasureSemidirectProductFormula.lean#L9-L88

import Mathlib
import Definitions.hex_20.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplementStatement
import Definitions.hex_a5.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterFunEqOfMapLeftMul
import Definitions.hex_31.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSemidirectProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModChar

theorem GlobalTheory.CompanionTheory.ModChar.modularCharacterFun_semidirect :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] (N M : Subgroup Q) [N.Normal] [LocallyCompactSpace N] [LocallyCompactSpace M], IsClosed (N : Set Q) → IsClosed (M : Set Q) → (∀ q, ∃ n ∈ N, ∃ m ∈ M, q = n * m) → (∀ x, x ∈ N → x ∈ M → x = 1) → ∀ (νN : Measure N) (νM : Measure M), νN.IsHaarMeasure → νN.IsMulRightInvariant → νM.IsHaarMeasure → νM.IsMulRightInvariant → ∀ δ : Q →* ℝ≥0, (∀ n ∈ N, δ n = 1) → (∀ m ∈ M, νN.map (fun n : N => MulAut.conjNormal m n) = (δ m)⁻¹ • νN) → ∀ q : Q, Measure.modularCharacterFun q = δ q := by sorry
