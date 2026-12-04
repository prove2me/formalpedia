-- Prove2me | Theorems.hex_7c.hex_33.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_iwasawa_abs
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.iwasawa_abs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:33:51.117685+00:00
-- url     : https://prove2.me/theorems/7c33344f-1727-585e-b39e-b9ffc3e30603
-- title:
--   Iwasawa: iwasawa abs
-- statement:
--   The Iwasawa construction uses the iwasawa abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L156-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L156-L197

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

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.iwasawa_abs (hc : ∀ a, c (c a) = a) (Jm : Matrix (Fin n) (Fin n) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) (hd : IsUnit Jm.det) (Xm Ym : Matrix (Fin n) (Fin r) R)
    (hxx : cT c Xm * Jm * Xm = 0) (hyy : cT c Ym * Jm * Ym = 0) (hxy : cT c Xm * Jm * Ym = 1)
    (hFT : FlagTransitive c 𝔬) (Λ : Submodule 𝔬 (Fin n → R))
    (hΛ : IsMaxEven c 𝔬 (Formalism.UG.hform c Jm) Λ) (g : GL (Fin n) R) (hg : g ∈ Formalism.UG.UJ c Jm) :
    ∃ P : GL (Fin n) R, P ∈ Formalism.UG.UJ c Jm ∧
      (∀ y, y ∈ Λ ↔ ((P⁻¹ * g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ y ∈ Λ) ∧
      ∃ B : Matrix (Fin r) (Fin r) R, B.BlockTriangular id ∧
        (P : Matrix (Fin n) (Fin n) R) * Xm = Xm * B := by sorry
