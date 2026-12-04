-- Prove2me | Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_lamZ_eq_hc
-- name    : Formalism.L2.Col.lamZ_eq_hc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:16:02.955652+00:00
-- url     : https://prove2.me/theorems/af1d23da-50c2-59cf-8161-9a33655c6580
-- title:
--   Col: lam Z eq hc
-- statement:
--   The Col construction uses the lam Z eq hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L68-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L68-L81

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

theorem Formalism.L2.Col.lamZ_eq_hc (u : Pr.Word) (τ : X.Tau) (i : Fin (kap R + 1)) :
    (lamZ W u τ i : ℝ) = (((W.hc u τ).u (kIdx i) : ℚ) : ℝ) - ((R.k : ℝ) - 1) / 2 + (i.1 : ℝ) := by sorry
