-- Prove2me | Theorems.hex_5f.hex_2b.Thm_GlobalTheory_T_split_centre_derivative_lie_action
-- name    : GlobalTheory.T.split_centre_derivative_lie_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:37:06.851134+00:00
-- url     : https://prove2.me/theorems/5f2b08eb-d75c-570f-8770-164cff0a52c5
-- title:
--   T: split centre derivative lie action
-- statement:
--   The T construction uses the split centre derivative lie action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreDerivativeLieActionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreDerivativeLieActionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_29.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_centre_derivative_lie_action : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a) (g : GA E a) (s : ℝ), HasDerivAt (fun s : ℝ => φ.1 (g * GlobalTheory.UnitaryBC.splitCentre E a s)) ((lie E a (oneL E a) φ).1 (g * GlobalTheory.UnitaryBC.splitCentre E a s)) s := by sorry
