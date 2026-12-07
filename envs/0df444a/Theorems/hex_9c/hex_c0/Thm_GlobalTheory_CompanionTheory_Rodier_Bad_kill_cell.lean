-- Prove2me | Theorems.hex_9c.hex_c0.Thm_GlobalTheory_CompanionTheory_Rodier_Bad_kill_cell
-- name    : GlobalTheory.CompanionTheory.Rodier.Bad.kill_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:31.841747+00:00
-- url     : https://prove2.me/theorems/9cc06036-2e7b-5f8e-ade5-fd53ba6cc429
-- title:
--   Bad: kill cell
-- statement:
--   The Bad construction uses the kill cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionOpenCellModuloWhittaker.lean#L56-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionOpenCellModuloWhittaker.lean#L56-L137

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_c9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenExhaustionStabilizes
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedUnipotentCompactExhaustion
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_ae.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellHeightStratification
import Definitions.hex_07.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentDescentOrOpenCell
import Definitions.hex_a3.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCharacterNontrivialOnCell
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellHeightLocalReduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionOpenCellModuloWhittaker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.Bad
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.Rodier.Bad.kill_cell (ψ : AddChar k Circle) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {h N : ℕ} (d : Fin h → ℕ)
    (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (f : IndSp (stdBlocks d hd) ρ)
    (w : Equiv.Perm (Fin N)) (hbad : cell k d hd w ≠ cell k d hd (wOpen d hd))
    (hcl : IsClosed ({g | f.1.1 g ≠ 0} ∩ cell k d hd w)) :
    ∃ f' : IndSp (stdBlocks d hd) ρ,
      f - f' ∈ twKer (parInd (stdBlocks d hd) ρ) (unipB k (Fin N)) (whitChar ψ N) ∧
      (∀ g, f'.1.1 g ≠ 0 → ∃ n ∈ unipB k (Fin N), f.1.1 (g * n) ≠ 0) ∧
      ∀ g ∈ cell k d hd w, f'.1.1 g = 0 := by sorry
