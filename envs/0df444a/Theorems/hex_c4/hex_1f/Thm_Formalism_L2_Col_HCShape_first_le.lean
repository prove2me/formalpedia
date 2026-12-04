-- Prove2me | Theorems.hex_c4.hex_1f.Thm_Formalism_L2_Col_HCShape_first_le
-- name    : Formalism.L2.Col.HCShape.first_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:02:08.832269+00:00
-- url     : https://prove2.me/theorems/c41f5d46-b009-58e3-adb9-ebc8654a6f35
-- title:
--   HCShape: first le
-- statement:
--   The HCShape construction uses the first le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L201-L205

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable {W}
variable {u : Pr.Word} {a b' S : ℝ}

theorem Formalism.L2.Col.HCShape.first_le (h : HCShape W u a b' S) (τ : X.Tau) (hτ : τ ∉ W.tops) :
    (W.aTop u τ : ℝ) ≤ 3 * S - ((R.k : ℝ) - 1) / 2 := by sorry
