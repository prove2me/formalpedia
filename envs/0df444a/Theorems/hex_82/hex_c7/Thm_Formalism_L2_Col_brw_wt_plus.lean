-- Prove2me | Theorems.hex_82.hex_c7.Thm_Formalism_L2_Col_brw_wt_plus
-- name    : Formalism.L2.Col.brw_wt_plus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:12.886166+00:00
-- url     : https://prove2.me/theorems/82c7afd3-b077-5563-8927-70bf46c18a62
-- title:
--   Col: brw wt plus
-- statement:
--   The Col construction uses the brw wt plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L51-L58

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}

theorem Formalism.L2.Col.brw_wt_plus (lam : Fin (κ + 1) → ℤ) :
    (wt (plus lam) : ℝ) = (wt lam : ℝ) - ((κ : ℝ) + 1) * (lam (Fin.last κ) : ℝ) := by sorry
