-- Prove2me | Theorems.hex_ce.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_class_map_of_archimedean
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.class_map_of_archimedean
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:11:08.439285+00:00
-- url     : https://prove2.me/theorems/cef069e5-20ed-51ef-8533-3d0cf4d4d8aa
-- title:
--   Trace Integrality: class map of archimedean
-- statement:
--   The Trace Integrality construction uses the class map of archimedean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdLinkOfArchimedean.lean#L97-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdLinkOfArchimedean.lean#L97-L151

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.class_map_of_archimedean (D : D7) (h : ClassMapT D) : ClassMap D := by sorry
