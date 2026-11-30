-- Prove2me | Theorems.hex_7b.hex_45.Thm_GlobalTheory_FdegRowsBound_count_pairs
-- name    : GlobalTheory.FdegRowsBound.count_pairs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:12:32.160508+00:00
-- url     : https://prove2.me/theorems/7b450a1f-4a08-5f44-9e49-7d2381104cfc
-- title:
--   Fdeg Rows Bound: count pairs
-- statement:
--   The Fdeg Rows Bound construction uses the count pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L120-L124

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.FdegRowsBound
open Finset

theorem GlobalTheory.FdegRowsBound.count_pairs (m : ℕ) :
    ∑ j : Fin m, (univ.filter (fun j' : Fin m => j < j')).card = m * (m - 1) / 2 := by sorry
