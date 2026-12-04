-- Prove2me | Theorems.hex_94.hex_18.Thm_Formalism_L2_Col_rlc_mem_idS_I
-- name    : Formalism.L2.Col.rlc_mem_idS_I
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:08.024832+00:00
-- url     : https://prove2.me/theorems/941887d1-246d-5a0f-8a20-50ac929c1f9f
-- title:
--   Col: rlc mem id S I
-- statement:
--   The Col construction uses the rlc mem id S I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L324-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L324-L341

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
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

theorem Formalism.L2.Col.rlc_mem_idS_I {t : Formalism.L2.Herm.intAf F E} (h : ∀ P ∈ ST, Formalism.L2.DIV.resS F P t = 0) :
    t ∈ Formalism.L2.DIV.idS F (rlc_I ST) := by sorry
