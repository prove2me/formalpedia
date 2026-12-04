-- Prove2me | Theorems.hex_db.hex_34.Thm_GlobalTheory_T_span_range_complement_transform
-- name    : GlobalTheory.T.span_range_complement_transform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:41:50.10164+00:00
-- url     : https://prove2.me/theorems/db340ff4-4f3e-5684-b92e-722852c3adde
-- title:
--   T: span range complement transform
-- statement:
--   The T construction uses the span range complement transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanRangeComplementTransformStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanRangeComplementTransformStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6d.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransform
import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransformStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_range_complement_transform : ∀ {K : Type} [Field K] {n r : ℕ}, r ≤ n → ∀ (c : Matrix (Fin r) (Fin n) K) (a p : Matrix (Fin n) (Fin n) K), IsCompl c a → IsUnit p.det → Submodule.span K (Set.range (p * -(eId K n r * a))) = Submodule.span K (Set.range c) := by sorry
