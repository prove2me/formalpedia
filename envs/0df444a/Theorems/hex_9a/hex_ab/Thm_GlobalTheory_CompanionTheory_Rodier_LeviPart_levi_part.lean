-- Prove2me | Theorems.hex_9a.hex_ab.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_levi_part
-- name    : GlobalTheory.CompanionTheory.Rodier.LeviPart.levi_part
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:19:17.443131+00:00
-- url     : https://prove2.me/theorems/9aabcb5a-4a75-5a3b-b9e7-a017b65e34bf
-- title:
--   Levi Part: levi part
-- statement:
--   The Levi Part construction uses the levi part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L192-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L192-L201

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_40.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.LeviPart

theorem GlobalTheory.CompanionTheory.Rodier.LeviPart.levi_part : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), (∀ (a : GL (Fin N) k) (ha : a ∈ unipL k d hd) (hb : a ∈ unipB k (Fin N)), ∃ m : unipM k d, pm k (wOpen d hd) * a * (pm k (wOpen d hd))⁻¹ = leviEmb k (stdBlocks d hd) m.1 ∧ whitChar ψ N ⟨a, hb⟩ = whitM d ψ m) ∧ ∀ m : unipM k d, ∃ a ∈ unipL k d hd, pm k (wOpen d hd) * a * (pm k (wOpen d hd))⁻¹ = leviEmb k (stdBlocks d hd) m.1 := by sorry
