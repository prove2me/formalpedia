-- Prove2me | Theorems.hex_71.hex_82.Thm_GlobalTheory_SphEis_Inhabitant_existsUnique_isLv
-- name    : GlobalTheory.SphEis.Inhabitant.existsUnique_isLv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:05:16.757207+00:00
-- url     : https://prove2.me/theorems/7182eee6-9ab4-5cc8-a0dd-acd0f09bbcc2
-- title:
--   Inhabitant: exists Unique is Lv
-- statement:
--   The Inhabitant construction uses the exists Unique is Lv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueIsLv.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueIsLv.lean#L17-L21

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsLv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.Inhabitant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem GlobalTheory.SphEis.Inhabitant.existsUnique_isLv (f : Fr σ J C D Z J₀) :
    ∃ lv : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J, IsLv σ J C D Z lv ∧ Function.Injective lv ∧
      ∀ lv', IsLv σ J C D Z lv' → lv' = lv := by sorry
