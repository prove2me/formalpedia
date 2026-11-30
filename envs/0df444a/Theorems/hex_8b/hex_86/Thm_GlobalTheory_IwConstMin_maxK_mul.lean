-- Prove2me | Theorems.hex_8b.hex_86.Thm_GlobalTheory_IwConstMin_maxK_mul
-- name    : GlobalTheory.IwConstMin.maxK_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:33.137305+00:00
-- url     : https://prove2.me/theorems/8b869819-d326-5cd2-aa88-5781fc571f12
-- title:
--   Iw Const Min: max K mul
-- statement:
--   The Iw Const Min construction uses the max K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean#L53-L58

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConstMin
variable {n : ℕ}

theorem GlobalTheory.IwConstMin.maxK_mul {ε : Fin n → Bool} {g h : Formalism.REAL.UJ ε} (hg : g ∈ maxK ε) (hh : h ∈ maxK ε) : g * h ∈ maxK ε := by sorry
