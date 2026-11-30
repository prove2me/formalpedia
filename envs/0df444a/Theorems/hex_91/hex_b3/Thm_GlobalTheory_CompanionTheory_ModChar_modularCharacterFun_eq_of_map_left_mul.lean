-- Prove2me | Theorems.hex_91.hex_b3.Thm_GlobalTheory_CompanionTheory_ModChar_modularCharacterFun_eq_of_map_left_mul
-- name    : GlobalTheory.CompanionTheory.ModChar.modularCharacterFun_eq_of_map_left_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:22:36.374099+00:00
-- url     : https://prove2.me/theorems/91b37385-17d1-4d62-b210-b42a8aac0e3d
-- title:
--   Mod Char: modular Character Fun eq of map left mul
-- statement:
--   The Mod Char construction uses the modular Character Fun eq of map left mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterFunEqOfMapLeftMul.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterFunEqOfMapLeftMul.lean#L7-L25

import Mathlib
import Definitions.hex_a5.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterFunEqOfMapLeftMul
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

theorem GlobalTheory.CompanionTheory.ModChar.modularCharacterFun_eq_of_map_left_mul :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] (ρ : Measure Q) [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure] [ρ.IsMulRightInvariant] (δ : Q →* ℝ≥0), (∀ q : Q, ρ.map (fun x => q * x) = (δ q)⁻¹ • ρ) → ∀ q : Q, Measure.modularCharacterFun q = δ q := by sorry
