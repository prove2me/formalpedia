-- Prove2me | Theorems.hex_9d.hex_4b.Thm_Formalism_L2_Col_HCShape_c1
-- name    : Formalism.L2.Col.HCShape.c1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:15:39.90357+00:00
-- url     : https://prove2.me/theorems/9d4b8b8f-664b-50ef-82c7-7038411b3cae
-- title:
--   HCShape: c1
-- statement:
--   The HCShape construction uses the c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L174-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L174-L186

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

theorem Formalism.L2.Col.HCShape.c1 (h : HCShape W u a b' S) (τ : X.Tau) (hτ : τ ∈ W.tops) :
    (wt (lamZ W u τ) : ℝ) ≤ W.aTop u τ + (R.k : ℝ) * S := by sorry
