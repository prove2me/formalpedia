-- Prove2me | Theorems.hex_93.hex_67.Thm_GlobalTheory_DualBound_opNorm_sq_le_hs
-- name    : GlobalTheory.DualBound.opNorm_sq_le_hs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:49:44.581198+00:00
-- url     : https://prove2.me/theorems/9367dcb3-0069-556f-8a23-802f65baf094
-- title:
--   Dual Bound: op Norm sq le hs
-- statement:
--   The Dual Bound construction uses the op Norm sq le hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtLowerBoundInverseDifferent.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtLowerBoundInverseDifferent.lean#L10-L29

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_a4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtLowerBoundInverseDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.DualBound

theorem GlobalTheory.DualBound.opNorm_sq_le_hs {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by sorry
