-- Prove2me | Theorems.hex_94.hex_26.Thm_GlobalTheory_FdegRowsBound_lamS_right
-- name    : GlobalTheory.FdegRowsBound.lamS_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:12:33.664952+00:00
-- url     : https://prove2.me/theorems/94264d25-8f6d-52ca-b49b-718459b4c948
-- title:
--   Fdeg Rows Bound: lam S right
-- statement:
--   The Fdeg Rows Bound construction uses the lam S right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FdegHCRowsMulSuperfactorialLeVandermonde.lean#L116-L118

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

theorem GlobalTheory.FdegRowsBound.lamS_right (R : Ranks) (P : HCParam R) (h : (R.k - 1) + R.m = R.r) (j : Fin R.m) :
    Formalism.MainNotions.S.lamS R P (Fin.cast h (Fin.natAdd (R.k - 1) j)) = -(P.b j : ℝ) := by sorry
