-- Prove2me | Theorems.hex_6b.hex_b6.Thm_Formalism_L2_Col_HCShape_last_nonneg
-- name    : Formalism.L2.Col.HCShape.last_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:02:33.279157+00:00
-- url     : https://prove2.me/theorems/6bb6efe0-4916-5714-ad31-e089947010bb
-- title:
--   HCShape: last nonneg
-- statement:
--   The HCShape construction uses the last nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L195-L199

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

theorem Formalism.L2.Col.HCShape.last_nonneg (h : HCShape W u a b' S) (τ : X.Tau) (hτ : τ ∉ W.tops) :
    ((R.k : ℝ) - 2) / 2 ≤ -(W.bTop u τ : ℝ) := by sorry
