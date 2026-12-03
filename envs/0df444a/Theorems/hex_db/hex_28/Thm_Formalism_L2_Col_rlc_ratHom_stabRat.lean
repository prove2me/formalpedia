-- Prove2me | Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
-- name    : Formalism.L2.Col.rlc_ratHom_stabRat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:13:18.987528+00:00
-- url     : https://prove2.me/theorems/db28051e-9a40-5f95-b8dc-3c58693593d9
-- title:
--   Col: rlc rat Hom stab Rat
-- statement:
--   The Col construction uses the rlc rat Hom stab Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L152-L154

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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.rlc_ratHom_stabRat (d : DecoSet E n ST SG) (a : MulAction.stabilizer (UF E n × H) d) :
    ratHom hc n (stabRat hc n ST SG H d a) = a.1.1 := by sorry
