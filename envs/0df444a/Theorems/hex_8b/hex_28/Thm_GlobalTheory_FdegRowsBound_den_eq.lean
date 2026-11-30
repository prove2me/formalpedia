-- Prove2me | Theorems.hex_8b.hex_28.Thm_GlobalTheory_FdegRowsBound_den_eq
-- name    : GlobalTheory.FdegRowsBound.den_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:12:14.227009+00:00
-- url     : https://prove2.me/theorems/8b28edc1-7584-5374-a251-8728c1b63178
-- title:
--   Fdeg Rows Bound: den eq
-- statement:
--   The Fdeg Rows Bound construction uses the den eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L27-L36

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

theorem GlobalTheory.FdegRowsBound.den_eq (n : ℕ) :
    ∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b), (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) =
      Formalism.MainNotions.StandardLattice.facProd n := by sorry
