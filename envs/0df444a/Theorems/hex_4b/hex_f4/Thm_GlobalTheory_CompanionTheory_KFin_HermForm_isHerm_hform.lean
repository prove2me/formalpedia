-- Prove2me | Theorems.hex_4b.hex_f4.Thm_GlobalTheory_CompanionTheory_KFin_HermForm_isHerm_hform
-- name    : GlobalTheory.CompanionTheory.KFin.HermForm.isHerm_hform
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:37:18.279215+00:00
-- url     : https://prove2.me/theorems/4bf47236-4c22-5613-bac2-cfdbe961766f
-- title:
--   Herm Form: is Herm hform
-- statement:
--   The Herm Form construction uses the is Herm hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L15-L26

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_68.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.HermForm
variable {A : Type} [CommRing A] (c : A →+* A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A)

theorem GlobalTheory.CompanionTheory.KFin.HermForm.isHerm_hform (hc : ∀ a, c (c a) = a) (hM : ∀ i j, c (M j i) = M i j) :
    IsHerm c (Formalism.UG.hform c M) := by sorry
