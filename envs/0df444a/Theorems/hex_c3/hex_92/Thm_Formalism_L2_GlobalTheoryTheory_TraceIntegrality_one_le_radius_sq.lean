-- Prove2me | Theorems.hex_c3.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_radius_sq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.one_le_radius_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:02:42.398839+00:00
-- url     : https://prove2.me/theorems/c3925166-0d44-5afa-8e4e-8a33ef6ea513
-- title:
--   Trace Integrality: one le radius sq
-- statement:
--   The Trace Integrality construction uses the one le radius sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsShort.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsShort.lean#L34-L41

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.one_le_radius_sq (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 1 ≤ C₀) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ radiusSq D u C₀ n := by sorry
