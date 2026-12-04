-- Prove2me | Theorems.hex_8a.hex_ac.Thm_Formalism_L2_Col_bTop_eq_hc
-- name    : Formalism.L2.Col.bTop_eq_hc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:15:25.13981+00:00
-- url     : https://prove2.me/theorems/8aacd55c-1e2a-5716-ad06-462e216f999c
-- title:
--   Col: b Top eq hc
-- statement:
--   The Col construction uses the b Top eq hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L100-L113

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

theorem Formalism.L2.Col.bTop_eq_hc (u : Pr.Word) (τ : X.Tau) :
    (((W.hc u τ).u (kLast R) : ℚ) : ℝ) = -(W.bTop u τ : ℝ) - ((R.k : ℝ) - 1) / 2 := by sorry
