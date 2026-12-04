-- Prove2me | Theorems.hex_ad.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_isoCount
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_isoCount
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:08.734295+00:00
-- url     : https://prove2.me/theorems/ad170014-9b86-5330-9a95-9ef765ea93fe
-- title:
--   Trace Integrality: ms Count of iso Count
-- statement:
--   The Trace Integrality construction uses the ms Count of iso Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean#L118-L119

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_isoCount (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀) (hI : IsoCount D C₀) : MsCount D C₀ := by sorry
