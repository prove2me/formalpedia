-- Prove2me | Theorems.hex_51.hex_5b.Thm_GlobalTheory_CompanionTheory_IrredMod_exists_average
-- name    : GlobalTheory.CompanionTheory.IrredMod.exists_average
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:06:33.494557+00:00
-- url     : https://prove2.me/theorems/515bcd98-cefd-531a-8126-a45fcbff0b5c
-- title:
--   Irred Mod: exists average
-- statement:
--   The Irred Mod construction uses the exists average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2Mem.lean#L83-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleCuspidalFormL2Mem.lean#L83-L125

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]

theorem GlobalTheory.CompanionTheory.IrredMod.exists_average [TopologicalSpace K] [IsTopologicalGroup K] (π : K →* (X →L[ℂ] X)) (hn : ∀ g v, ‖π g v‖ = ‖v‖)
    (U : Subgroup K) (hU : IsCompact (U : Set K)) {F : X} (hF : IsOpen {g | π g F = F}) (A : Submodule ℂ X)
    (hA : ∀ g, ∀ v ∈ A, π g v ∈ A) (hFA : F ∈ A) :
    ∃ F' ∈ A, (∀ u ∈ U, π u F' = F') ∧ ∀ m, (∀ u ∈ U, π u m = m) → ⟪m, F'⟫_ℂ = ⟪m, F⟫_ℂ := by sorry
