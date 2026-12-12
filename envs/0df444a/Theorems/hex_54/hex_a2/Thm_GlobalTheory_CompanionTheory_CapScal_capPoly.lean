-- Prove2me | Theorems.hex_54.hex_a2.Thm_GlobalTheory_CompanionTheory_CapScal_capPoly
-- name    : GlobalTheory.CompanionTheory.CapScal.capPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:30.339313+00:00
-- url     : https://prove2.me/theorems/54a2d812-af50-5374-b62a-1a47326d519f
-- title:
--   Cap Scal: cap Poly
-- statement:
--   The Cap Scal construction uses the cap Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L461-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L461-L502

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.capPoly {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R] {A : Type} [Ring A] [Algebra ℂ A] (ι : R →ₐ[ℂ] A) (t : ℕ)
    (q : ℂ → A) (c : ℕ → A) (hq : ∀ u, q u = ∑ k ∈ range (t + 1), u ^ k • c k) (h1 : c t = 1)
    (hmem : ∀ u, q u ∈ ι.range) :
    ∃ p : R[X], p.Monic ∧ p.natDegree = t ∧ (∀ u : ℂ, ι (p.eval (algebraMap ℂ R u)) = q u) ∧
      ∀ k ≤ t, ι (p.coeff k) = c k := by sorry
