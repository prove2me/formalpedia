-- Prove2me | Theorems.hex_57.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msBound_eq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msBound_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:11.839064+00:00
-- url     : https://prove2.me/theorems/57371f56-a72f-54e4-a42b-4999ebb5952a
-- title:
--   Trace Integrality: ms Bound eq
-- statement:
--   The Trace Integrality construction uses the ms Bound eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L17-L19

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msBound_eq (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) :
    msBound D u C₀ n = msLat D u C₀ n +
      2 * D.R.f * (n : ℝ) ^ 2 * (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) := by sorry
