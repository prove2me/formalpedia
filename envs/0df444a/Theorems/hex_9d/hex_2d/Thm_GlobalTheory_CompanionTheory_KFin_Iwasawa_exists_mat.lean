-- Prove2me | Theorems.hex_9d.hex_2d.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_exists_mat
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.exists_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:57.339488+00:00
-- url     : https://prove2.me/theorems/9d2d2b18-efb0-5b42-93c4-fbe91d1b974e
-- title:
--   Iwasawa: exists mat
-- statement:
--   The Iwasawa construction uses the exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L113-L125

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat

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

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.exists_mat (Jm : Matrix (Fin n) (Fin n) R) (p : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (hp : ∀ x y, Formalism.UG.hform c Jm (p x) (p y) = Formalism.UG.hform c Jm x y) :
    ∃ P : GL (Fin n) R, P ∈ Formalism.UG.UJ c Jm ∧ ∀ y, (P : Matrix (Fin n) (Fin n) R) *ᵥ y = p y := by sorry
