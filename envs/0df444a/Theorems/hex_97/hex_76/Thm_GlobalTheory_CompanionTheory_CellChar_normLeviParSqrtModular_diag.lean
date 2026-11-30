-- Prove2me | Theorems.hex_97.hex_76.Thm_GlobalTheory_CompanionTheory_CellChar_normLeviParSqrtModular_diag
-- name    : GlobalTheory.CompanionTheory.CellChar.normLeviParSqrtModular_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:15:57.42241+00:00
-- url     : https://prove2.me/theorems/97767c14-2781-58f3-a347-5fc083d34790
-- title:
--   Cell Char: norm Levi Par Sqrt Modular diag
-- statement:
--   The Cell Char construction uses the norm Levi Par Sqrt Modular diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L198-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L198-L215

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompat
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
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellChar
open ValuativeRel GroundTheory.Automorphic.GLnLocal
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β'] {N : ℕ}
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β' → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]

theorem GlobalTheory.CompanionTheory.CellChar.normLeviParSqrtModular_diag (e : (Σ i, m i) ≃ Fin N) (f : ∀ i, (Σ j, c i j) ≃ m i)
    (β δ : Fin N → ℕ) (hβ : ∀ x y, β x < β y ↔ blk e x < blk e y)
    (hδ : ∀ i j j' (t : c i j) (t' : c i j'),
      δ (e ⟨i, f i ⟨j, t⟩⟩) < δ (e ⟨i, f i ⟨j', t'⟩⟩) ↔ j < j')
    (x : Levi k m) (hx : x ∈ relParab k f) (μ : Fin N → ℤ)
    (hd : leviEmb k e x = GroundTheory.Automorphic.Cartan.diagPow k N μ) :
    normLeviParSqrtModular k β δ ⟨GroundTheory.Automorphic.Cartan.diagPow k N μ,
      GroundTheory.Automorphic.Parabolic.diagPow_mem_leviPar μ⟩ =
      ((relDeltaHalf k c (relProj k f ⟨x, hx⟩) : ℂˣ) : ℂ) := by sorry
