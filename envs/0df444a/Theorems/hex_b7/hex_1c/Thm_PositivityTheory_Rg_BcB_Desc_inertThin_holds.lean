-- Prove2me | Theorems.hex_b7.hex_1c.Thm_PositivityTheory_Rg_BcB_Desc_inertThin_holds
-- name    : PositivityTheory.Rg.BcB.Desc.inertThin_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:14.370888+00:00
-- url     : https://prove2.me/theorems/b71c04f4-ac53-55a7-890f-c8b2531dd755
-- title:
--   Desc: inert Thin holds
-- statement:
--   The Desc construction uses the inert Thin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L154-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L154-L241

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc
open IT

theorem PositivityTheory.Rg.BcB.Desc.inertThin_holds : InertThin := by sorry
