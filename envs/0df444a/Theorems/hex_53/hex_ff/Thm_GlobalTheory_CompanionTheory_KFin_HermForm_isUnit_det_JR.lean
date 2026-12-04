-- Prove2me | Theorems.hex_53.hex_ff.Thm_GlobalTheory_CompanionTheory_KFin_HermForm_isUnit_det_JR
-- name    : GlobalTheory.CompanionTheory.KFin.HermForm.isUnit_det_JR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:33:59.250345+00:00
-- url     : https://prove2.me/theorems/53ff7cb6-057d-549a-b7f6-ac1b5ce38ff4
-- title:
--   Herm Form: is Unit det JR
-- statement:
--   The Herm Form construction uses the is Unit det JR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfect.lean#L74-L79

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.CompanionTheory.KFin.HermForm.isUnit_det_JR (h : J.det ≠ 0) : IsUnit (JR (F := F) R J).det := by sorry
