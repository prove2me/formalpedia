-- Prove2me | Theorems.hex_b7.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Link5F_of_three
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link5F_of_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:01:21.566476+00:00
-- url     : https://prove2.me/theorems/b75582ca-0dcc-5201-bcc5-ff95667e19c4
-- title:
--   Trace Integrality: Link5 F of three
-- statement:
--   The Trace Integrality construction uses the Link5 F of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlopeEq.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlopeEq.lean#L62-L66

import Mathlib
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link5F_of_three (h1 : TSpanEqVV) (h2 : ZBasisStd) (h3 : ∀ D, QSlope D) : Link5F := by sorry
