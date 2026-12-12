-- Prove2me | Theorems.hex_4d.hex_31.Thm_GlobalTheory_CompanionTheory_CapScal_capCoeffs
-- name    : GlobalTheory.CompanionTheory.CapScal.capCoeffs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:35:55.572166+00:00
-- url     : https://prove2.me/theorems/4d316b68-eaf8-5953-bc9f-5bbc49fc1eb7
-- title:
--   Cap Scal: cap Coeffs
-- statement:
--   The Cap Scal construction uses the cap Coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L443-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L443-L459

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.CompanionTheory.CapScal.capCoeffs {A : Type} [Ring A] [Algebra ℂ A] {n t : ℕ} (ht : 0 < t) (F : Fin n → Fin n → A)
    (e : Fin t → Fin n) (he : Function.Injective e) (s : ℂ) :
    ∃ c : ℕ → A, c t = 1 ∧ c (t - 1) = ∑ i, F (e i) (e i) - ((t : ℂ) * s) • (1 : A) ∧
      ∀ u : ℂ, Formalism.REAL.qminor F e e (u - s + ((t : ℂ) - 1) / 2) = ∑ k ∈ range (t + 1), u ^ k • c k := by sorry
