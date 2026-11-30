-- Prove2me | Theorems.hex_98.hex_40.Thm_GlobalTheory_OmegaLeast_opNorm_le_sqrt_hs
-- name    : GlobalTheory.OmegaLeast.opNorm_le_sqrt_hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:05:46.775026+00:00
-- url     : https://prove2.me/theorems/98406b5d-c6ca-5b3b-878b-4af569ceb85b
-- title:
--   Omega Least: op Norm le sqrt hs
-- statement:
--   The Omega Least construction uses the op Norm le sqrt hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou.lean#L16-L29

import Mathlib
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep Formalism.HN
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.OmegaLeast
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.OmegaLeast.opNorm_le_sqrt_hs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖A‖ ≤ Real.sqrt (Formalism.REAL.hs A) := by sorry
