-- Prove2me | Theorems.hex_91.hex_b9.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_cT_mul_apply
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.cT_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:35:11.141947+00:00
-- url     : https://prove2.me/theorems/91b92cd0-7d9f-59b5-b7f2-734df526716b
-- title:
--   Iwasawa: c T mul apply
-- statement:
--   The Iwasawa construction uses the c T mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L55-L59

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Iwasawa
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)
variable {n r : ℕ}

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.cT_mul_apply (Jm : Matrix (Fin n) (Fin n) R) {k l : ℕ} (M : Matrix (Fin n) (Fin k) R)
    (N : Matrix (Fin n) (Fin l) R) (i : Fin k) (j : Fin l) :
    (cT c M * Jm * N) i j = Formalism.UG.hform c Jm (fun a => M a i) (fun a => N a j) := by sorry
