-- Prove2me | Theorems.hex_da.hex_c9.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_hform_eq
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.hform_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:34:47.284539+00:00
-- url     : https://prove2.me/theorems/dac99600-e8b4-52aa-bd29-63d94dca8941
-- title:
--   Iwasawa: hform eq
-- statement:
--   The Iwasawa construction uses the hform eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L51-L53

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
import Theorems.hex_91.hex_eb.Thm_GlobalTheory_Mem_ClassFinite_hform_eq
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_Member_RatElt_hform_eq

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

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.hform_eq (Jm : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    Formalism.UG.hform c Jm x y = (fun i => c (x i)) ⬝ᵥ (Jm *ᵥ y) := by sorry
