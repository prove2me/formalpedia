-- Prove2me | Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Col_rlc_single_mem
-- name    : Formalism.L2.Col.rlc_single_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:21.708946+00:00
-- url     : https://prove2.me/theorems/c09ae03b-b1b4-5728-b706-009279eb8b7d
-- title:
--   Col: rlc single mem
-- statement:
--   The Col construction uses the rlc single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L343-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L343-L358

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.rlc_single_mem (i : Fin n) (a : 𝓞 E) (h : i = lastIdx n → ∀ P ∈ ST, a ∈ P.asIdeal) :
    (Pi.single i (iA F E (algebraMap (𝓞 E) E a)) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈
      Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST) := by sorry
