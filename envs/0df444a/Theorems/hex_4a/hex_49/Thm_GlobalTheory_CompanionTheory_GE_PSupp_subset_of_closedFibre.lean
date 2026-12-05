-- Prove2me | Theorems.hex_4a.hex_49.Thm_GlobalTheory_CompanionTheory_GE_PSupp_subset_of_closedFibre
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.subset_of_closedFibre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:47.791639+00:00
-- url     : https://prove2.me/theorems/4a4941ae-7ce1-59c3-9960-e62779c6ddf9
-- title:
--   PSupp: subset of closed Fibre
-- statement:
--   The PSupp construction uses the subset of closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsetOfClosedFibre.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsetOfClosedFibre.lean#L30-L44

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_01.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedMissingClosedFibreEmpty
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp

theorem GlobalTheory.CompanionTheory.GE.PSupp.subset_of_closedFibre {A : Type} [CommRing A] (I : Ideal A) (hI : IsAdicComplete I A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens) (C : Set X)
    (hC : IsClosed C) (h : ∀ x ∈ C, I ≤ ((X ↘ Spec (.of A)).base x).asIdeal → x ∈ (O : Set X)) :
    C ⊆ O := by sorry
