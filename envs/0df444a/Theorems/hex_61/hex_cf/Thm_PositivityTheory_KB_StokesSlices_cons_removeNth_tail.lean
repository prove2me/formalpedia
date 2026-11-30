-- Prove2me | Theorems.hex_61.hex_cf.Thm_PositivityTheory_KB_StokesSlices_cons_removeNth_tail
-- name    : PositivityTheory.KB.StokesSlices.cons_removeNth_tail
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:00:05.336331+00:00
-- url     : https://prove2.me/theorems/61cf244c-b6a6-504f-8637-9e92afabcc44
-- title:
--   Stokes Slices: cons remove Nth tail
-- statement:
--   The Stokes Slices construction uses the cons remove Nth tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/AlternatingMapSubBaseEqAlternatingSumRemoveNth.lean#L43-L48

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_67.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_AlternatingMapSubBaseEqAlternatingSumRemoveNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem PositivityTheory.KB.StokesSlices.cons_removeNth_tail {q : ℕ} (v : Fin (q + 2) → V) (j : Fin (q + 1)) :
    Matrix.vecCons (v 0) (j.removeNth (Fin.tail v)) = j.succ.removeNth v := by sorry
