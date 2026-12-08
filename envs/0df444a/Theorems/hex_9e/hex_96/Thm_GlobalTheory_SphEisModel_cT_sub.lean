-- Prove2me | Theorems.hex_9e.hex_96.Thm_GlobalTheory_SphEisModel_cT_sub
-- name    : GlobalTheory.SphEisModel.cT_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:07:16.122953+00:00
-- url     : https://prove2.me/theorems/9e962794-15ac-5c64-91ea-30fbbda40c4c
-- title:
--   Sph Eis Model: c T sub
-- statement:
--   The Sph Eis Model construction uses the c T sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L21-L21

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_Core_Rk_IwArch_cT_sub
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

theorem GlobalTheory.SphEisModel.cT_sub {p q : Type} (X Y : Matrix p q A) : cT s (X - Y) = cT s X - cT s Y := by sorry
