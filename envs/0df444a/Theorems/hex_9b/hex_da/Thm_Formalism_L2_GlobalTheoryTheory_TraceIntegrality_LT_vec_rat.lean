-- Prove2me | Theorems.hex_9b.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_vec_rat
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.vec_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:35.74073+00:00
-- url     : https://prove2.me/theorems/9bda8323-b1d7-57d2-9ede-ba5c2136574d
-- title:
--   LT: vec rat
-- statement:
--   The LT construction uses the vec rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L62-L68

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.vec_rat {S : HSpace E} (M : Model S) (σ : E →+* ℂ) (r : ℚ) (x : S.V) :
    vec M σ ((r : E) • x) = (r : ℂ) • vec M σ x := by sorry
