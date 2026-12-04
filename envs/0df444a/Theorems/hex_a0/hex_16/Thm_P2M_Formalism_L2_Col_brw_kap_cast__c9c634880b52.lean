-- Prove2me | Theorems.hex_a0.hex_16.Thm_P2M_Formalism_L2_Col_brw_kap_cast__c9c634880b52
-- name    : P2M_Formalism_L2_Col_brw_kap_cast__c9c634880b52
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:15:48.173431+00:00
-- url     : https://prove2.me/theorems/a0160193-45e4-5557-b2f4-06adaae404d6
-- title:
--   P2 M Formalism L2 Col brw kap cast  c9c634880b52: P2 M Formalism L2 Col brw kap cast  c9c634880b52
-- statement:
--   The P2 M Formalism L2 Col brw kap cast  c9c634880b52 construction uses the P2 M Formalism L2 Col brw kap cast  c9c634880b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L87-L89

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

theorem P2M_Formalism_L2_Col_brw_kap_cast__c9c634880b52 (R : Ranks) : (kap R : ℝ) = (R.k : ℝ) - 1 := by sorry

alias «Formalism».«L2».«Col».«brw_kap_cast'» := P2M_Formalism_L2_Col_brw_kap_cast__c9c634880b52
