-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GlobalTheory_CompanionTheory_GeomCell_relEmb_mem_relParab
-- name    : GlobalTheory.CompanionTheory.GeomCell.relEmb_mem_relParab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:50.699414+00:00
-- url     : https://prove2.me/theorems/4d5b3532-3bc2-59e5-9b41-7ea64aaa7eb7
-- title:
--   Geom Cell: rel Emb mem rel Parab
-- statement:
--   The Geom Cell construction uses the rel Emb mem rel Parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIntersectionConjugate.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIntersectionConjugate.lean#L118-L119

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_8a.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRefinementBlockOrderStatement
import Definitions.hex_a9.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRefinementParabolicStatement
import Definitions.hex_7e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEquivContinuousStatement
import Definitions.hex_e5.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDoubleCosetIntersectionStatement
import Definitions.hex_e3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompatStatement
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCountReindexEquivsStatement
import Definitions.hex_3e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIntersectionConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeomCell
open GroundTheory.Automorphic.Parabolic (leviPar normLeviParSqrtModular normLeviParInvSqrtModular innerJacquetSpace leviUnipotent cellLeviSubIncl cellInnerHom leviInfIncl levJacquetAction innerJacquetRep)
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β'] {N : ℕ}
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β' → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
  {c : α → β' → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]

theorem GlobalTheory.CompanionTheory.GeomCell.relEmb_mem_relParab (f : ∀ i, (Σ j, c i j) ≃ m i) (q : ∀ i, Levi k (c i)) :
    relEmb k f q ∈ relParab k f := by sorry
