-- Prove2me | Theorems.hex_7b.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_norm_psi_sq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.norm_psi_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:21.39759+00:00
-- url     : https://prove2.me/theorems/7bd7e348-d23a-47a8-b1af-3996bc5acd25
-- title:
--   LT: norm psi sq
-- statement:
--   The LT construction uses the norm psi sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L93-L102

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.norm_psi_sq {S : HSpace E} (M : Model S) (x : S.V) : ‖psi M x‖ ^ 2 = trR (S.hT x x) := by sorry
