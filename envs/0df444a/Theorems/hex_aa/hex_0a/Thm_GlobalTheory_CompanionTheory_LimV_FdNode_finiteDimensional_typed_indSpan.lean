-- Prove2me | Theorems.hex_aa.hex_0a.Thm_GlobalTheory_CompanionTheory_LimV_FdNode_finiteDimensional_typed_indSpan
-- name    : GlobalTheory.CompanionTheory.LimV.FdNode.finiteDimensional_typed_indSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:25:08.160487+00:00
-- url     : https://prove2.me/theorems/aa0ae768-00a2-58cf-aab2-22d4d1769b78
-- title:
--   Fd Node: finite Dimensional typed ind Span
-- statement:
--   The Fd Node construction uses the finite Dimensional typed ind Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalTypedNode.lean#L59-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalTypedNode.lean#L59-L96

import Mathlib
import Definitions.hex_12.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSetStatement
import Definitions.hex_f2.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedFirstBlockRestrictionStatement
import Definitions.hex_fb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestrictionStatement
import Definitions.hex_eb.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInfStatement
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpanStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_53.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedNode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.FdNode

theorem GlobalTheory.CompanionTheory.LimV.FdNode.finiteDimensional_typed_indSpan : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ} (U₁ : Submodule ℂ (Sm E r)) (U₂ : Submodule ℂ (Sm E s)), (∀ (K : Subgroup (GL (Fin r) (Af E))) (W : Submodule ℂ (Kinf E r → ℂ)), IsOpen (K : Set (GL (Fin r) (Af E))) → FiniteDimensional ℂ W → FiniteDimensional ℂ (typed U₁ K W)) → (∀ (K : Subgroup (GL (Fin s) (Af E))) (W : Submodule ℂ (Kinf E s → ℂ)), IsOpen (K : Set (GL (Fin s) (Af E))) → FiniteDimensional ℂ W → FiniteDimensional ℂ (typed U₂ K W)) → ∀ (K : Subgroup (GL (Fin (r + s)) (Af E))) (W : Submodule ℂ (Kinf E (r + s) → ℂ)), IsOpen (K : Set (GL (Fin (r + s)) (Af E))) → FiniteDimensional ℂ W → FiniteDimensional ℂ (typed (indSpan U₁ U₂) K W) := by sorry
