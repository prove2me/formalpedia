-- Prove2me | Theorems.hex_c4.hex_e4.Thm_GlobalTheory_SphEisModel_gram_unip_iff
-- name    : GlobalTheory.SphEisModel.gram_unip_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:05:23.058702+00:00
-- url     : https://prove2.me/theorems/c4e465d4-0ef7-5f45-b361-d76b8d027d12
-- title:
--   Sph Eis Model: gram unip iff
-- statement:
--   The Sph Eis Model construction uses the gram unip iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L90-L108

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.SphEisModel
open GlobalTheory.SphEis
open Formalism.UG (cT_mul cT_one)
variable {A : Type} [CommRing A] {s : A →+* A} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {C D C' D' : Matrix (Fin n) (Fin j) A} {Z Z' : Matrix (Fin n) (Fin m) A} {J₀ Ji : Matrix (Fin m) (Fin m) A}

theorem GlobalTheory.SphEisModel.gram_unip_iff (hs : ∀ x, s (s x) = x) (g : Gram s J C D Z J₀) (h₀ : cT s Ji * J₀ = 1) (hi : J₀ * Ji = 1)
    (b : Matrix (Fin j) (Fin m) A) (c : Matrix (Fin j) (Fin j) A) :
    Gram s J C (D - Z * (Ji * cT s b) + C * c) (Z + C * b) J₀ ↔ c + cT s c + b * (Ji * cT s b) = 0 := by sorry
