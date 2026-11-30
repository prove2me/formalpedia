-- Prove2me | Theorems.hex_c4.hex_3a.Thm_GlobalTheory_CompanionTheory_GeomCell_cell_equiv
-- name    : GlobalTheory.CompanionTheory.GeomCell.cell_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:36.268557+00:00
-- url     : https://prove2.me/theorems/c43a97c6-7451-5ac5-9de0-ab52bda06c9d
-- title:
--   Geom Cell: cell equiv
-- statement:
--   The Geom Cell construction uses the cell equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIntersectionConjugate.lean#L123-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIntersectionConjugate.lean#L123-L204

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
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
variable {k}

theorem GlobalTheory.CompanionTheory.GeomCell.cell_equiv (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j)
    (e : (Σ i, m i) ≃ Fin N) (β : Fin N → ℕ) (hβ : ∀ x y, β x < β y ↔ blk e x < blk e y)
    (φ : Levi k m ≃* levi k N β)
    (hφ : ∀ g, ((φ g : levi k N β) : GL (Fin N) k) = leviEmb k e g)
    (e' : (Σ j, m' j) ≃ Fin N) (γ : Fin N → ℕ) (hγ : ∀ x y, γ x < γ y ↔ blk e' x < blk e' y)
    (φ' : Levi k m' ≃* levi k N γ)
    (hφ' : ∀ g, ((φ' g : levi k N γ) : GL (Fin N) k) = leviEmb k e' g)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k m) W)
    (w : Equiv.Perm (Fin N))
    (hcell : ∀ i j (t : c i j), w (e' ⟨j, g j ⟨i, t⟩⟩) = e ⟨i, f i ⟨j, t⟩⟩) :
    Nonempty (Representation.Equiv
      ((indRep (cellLeviSub k β γ w) (normInducing (ρ.comp φ.symm.toMonoidHom) γ w)).comp
        φ'.toMonoidHom) (cellFunctor f g ρ)) := by sorry
