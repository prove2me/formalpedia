-- Prove2me | Theorems.hex_85.hex_1b.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_isPerfect_hform
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.isPerfect_hform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:33:28.019115+00:00
-- url     : https://prove2.me/theorems/851b6fa1-48d1-5caf-8f8d-cfd10588f4ce
-- title:
--   Iwasawa: is Perfect hform
-- statement:
--   The Iwasawa construction uses the is Perfect hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L75-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L75-L102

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

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.isPerfect_hform (hc : ∀ a, c (c a) = a) (Jm : Matrix (Fin n) (Fin n) R)
    (hd : IsUnit Jm.det) : IsPerfect (Formalism.UG.hform c Jm) := by sorry
