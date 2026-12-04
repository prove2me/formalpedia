-- Prove2me | Theorems.hex_80.hex_a3.Thm_Formalism_L2_Col_rll_mem_hat_base
-- name    : Formalism.L2.Col.rll_mem_hat_base
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:52.761441+00:00
-- url     : https://prove2.me/theorems/80a37afc-2161-52b6-9832-ffd9bcf91ade
-- title:
--   Col: rll mem hat base
-- statement:
--   The Col construction uses the rll mem hat base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L275-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L275-L346

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (n : ℕ) [NeZero n] (ST : Finset (Pl E))

theorem Formalism.L2.Col.rll_mem_hat_base (z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) :
    z ∈ Formalism.L2.Herm.hatL (F := F) (baseLb E n ST) ↔ ∃ y : Fin n → Formalism.L2.Herm.intAf F E,
      (∀ i, (y i : E ⊗[F] Formalism.L2.Herm.Af F) = z i) ∧ ∀ P ∈ ST, resS F P (y (lastIdx n)) = 0 := by sorry
