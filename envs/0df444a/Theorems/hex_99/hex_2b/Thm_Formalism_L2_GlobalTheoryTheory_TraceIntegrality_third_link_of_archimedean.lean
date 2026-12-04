-- Prove2me | Theorems.hex_99.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_third_link_of_archimedean
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.third_link_of_archimedean
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:11:03.565147+00:00
-- url     : https://prove2.me/theorems/992ba7b7-7526-5322-895e-f26abaadae2f
-- title:
--   Trace Integrality: third link of archimedean
-- statement:
--   The Trace Integrality construction uses the third link of archimedean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdLinkOfArchimedean.lean#L153-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdLinkOfArchimedean.lean#L153-L153

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
import Definitions.hex_bf.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
import Definitions.hex_e4.hex_bc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MuMaxLeMon
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ShortAtMeanLog
import Definitions.hex_82.hex_54.Def_Formalism_LocalToGlobal_Columns_MaxSlopeSummandOfFock
import Definitions.hex_1c.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdLinkOfArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.third_link_of_archimedean (h : ∀ D, ClassMapT D) : Link6F := by sorry
