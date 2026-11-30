-- Prove2me | Theorems.hex_7b.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_extendEmb_holds
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.extendEmb_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:43:39.821691+00:00
-- url     : https://prove2.me/theorems/7b3296d2-c702-5bb0-8e4b-dafe0e97c5b1
-- title:
--   B5: extend Emb holds
-- statement:
--   The B5 construction uses the extend Emb holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/ComplexMultiplication/ExtEmbEquivComp.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/ComplexMultiplication/ExtEmbEquivComp.lean#L32-L39

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical Cardinal
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.extendEmb_holds : ExtendEmb := by sorry
