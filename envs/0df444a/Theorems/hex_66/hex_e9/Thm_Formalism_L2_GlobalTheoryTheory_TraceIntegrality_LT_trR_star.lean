-- Prove2me | Theorems.hex_66.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_trR_star
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_star
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:38.52353+00:00
-- url     : https://prove2.me/theorems/66e98c7d-0ea9-5eca-afcb-b4cb97503de9
-- title:
--   LT: tr R star
-- statement:
--   The LT construction uses the tr R star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L28-L31

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_star (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (a : E) : trR (star a) = trR a := by sorry
