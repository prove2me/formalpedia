-- Prove2me | Theorems.hex_8c.hex_d9.Thm_GlobalTheory_CompanionTheory_LeviAdm_isAdmissible_of_parInd
-- name    : GlobalTheory.CompanionTheory.LeviAdm.isAdmissible_of_parInd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:47.879789+00:00
-- url     : https://prove2.me/theorems/8cd9ab7f-f227-5663-9c3b-8e7f5f83bb39
-- title:
--   Levi Adm: is Admissible of par Ind
-- statement:
--   The Levi Adm construction uses the is Admissible of par Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfSmIndFixed.lean#L98-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalOfSmIndFixed.lean#L98-L133

import Mathlib
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviAdm

theorem GlobalTheory.CompanionTheory.LeviAdm.isAdmissible_of_parInd : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {s : ℕ} (d : Fin s → ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W),
    IsSmooth ρ → IsAdmissible (parInd (GlobalTheory.CompanionTheory.BZInd.stdE d) ρ) → IsAdmissible ρ := by sorry
