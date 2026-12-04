-- Prove2me | Theorems.hex_a4.hex_c5.Thm_GlobalTheory_Mem_Top_V4_muIsW_of_muIs
-- name    : GlobalTheory.Mem.Top.V4.muIsW_of_muIs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:30.03026+00:00
-- url     : https://prove2.me/theorems/a4c5ab90-654e-5d15-a4a0-c91eb9fbf540
-- title:
--   V4: mu Is W of mu Is
-- statement:
--   The V4 construction uses the mu Is W of mu Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RationalRootsDef.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RationalRootsDef.lean#L34-L36

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.V4.muIsW_of_muIs {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B} {xi : X.C.Tup → HChar X.B.host.E} (h : MuIs X f T xi) :
    MuIsW X f T {w | X.B.places.resChar w ∈ T.pl} xi := by sorry
