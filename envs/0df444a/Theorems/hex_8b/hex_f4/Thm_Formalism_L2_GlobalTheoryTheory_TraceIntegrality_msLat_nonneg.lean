-- Prove2me | Theorems.hex_8b.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msLat_nonneg
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msLat_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:27:38.540001+00:00
-- url     : https://prove2.me/theorems/8bf44b02-379e-5d65-b4b3-4ff38b3b2e69
-- title:
--   Trace Integrality: ms Lat nonneg
-- statement:
--   The Trace Integrality construction uses the ms Lat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L58-L74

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msLat_nonneg (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 1 ≤ C₀) (n : ℕ) : 0 ≤ msLat D u C₀ n := by sorry
