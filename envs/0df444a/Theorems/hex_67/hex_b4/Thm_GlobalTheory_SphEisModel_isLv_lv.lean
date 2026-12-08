-- Prove2me | Theorems.hex_67.hex_b4.Thm_GlobalTheory_SphEisModel_isLv_lv
-- name    : GlobalTheory.SphEisModel.isLv_lv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:47:40.782687+00:00
-- url     : https://prove2.me/theorems/67b4f8d9-22de-5a0e-a01f-3a0ff9358319
-- title:
--   Sph Eis Model: is Lv lv
-- statement:
--   The Sph Eis Model construction uses the is Lv lv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L189-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ContinuousLvMat.lean#L189-L202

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem GlobalTheory.SphEisModel.isLv_lv (f : Fr σ J C D Z J₀) : IsLv σ J C D Z (lv f) := by sorry
