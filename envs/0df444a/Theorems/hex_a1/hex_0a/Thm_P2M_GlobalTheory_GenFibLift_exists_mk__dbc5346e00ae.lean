-- Prove2me | Theorems.hex_a1.hex_0a.Thm_P2M_GlobalTheory_GenFibLift_exists_mk__dbc5346e00ae
-- name    : P2M_GlobalTheory_GenFibLift_exists_mk__dbc5346e00ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:54.689261+00:00
-- url     : https://prove2.me/theorems/a10abd73-9b78-553b-938d-e2375aaed012
-- title:
--   P2 M Global Theory Gen Fib Lift exists mk  dbc5346e00ae: P2 M Global Theory Gen Fib Lift exists mk  dbc5346e00ae
-- statement:
--   The P2 M Global Theory Gen Fib Lift exists mk  dbc5346e00ae construction uses the P2 M Global Theory Gen Fib Lift exists mk  dbc5346e00ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L24-L30

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.GenFibLift
open GlobalTheory.LocAcyc

theorem P2M_GlobalTheory_GenFibLift_exists_mk__dbc5346e00ae {T O : Type} [CommRing T] [CommRing O] [Algebra T O] (x : GenFib T O) :
    ∃ (a : O) (t : nonZeroDivisors T), x = IsLocalization.mk' (GenFib T O) a (den t) := by sorry

alias «GlobalTheory».«GenFibLift».«exists_mk'» := P2M_GlobalTheory_GenFibLift_exists_mk__dbc5346e00ae
