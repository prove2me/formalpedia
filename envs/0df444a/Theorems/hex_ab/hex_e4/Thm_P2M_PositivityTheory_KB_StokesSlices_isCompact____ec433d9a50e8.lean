-- Prove2me | Theorems.hex_ab.hex_e4.Thm_P2M_PositivityTheory_KB_StokesSlices_isCompact____ec433d9a50e8
-- name    : P2M_PositivityTheory_KB_StokesSlices_isCompact____ec433d9a50e8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:41.424541+00:00
-- url     : https://prove2.me/theorems/abe418e5-4c84-4987-9d61-56533225fe65
-- title:
--   P2 M Positivity Theory KB Stokes Slices is Compact    ec433d9a50e8: P2 M Positivity Theory KB Stokes Slices is Compact    ec433d9a50e8
-- statement:
--   The P2 M Positivity Theory KB Stokes Slices is Compact    ec433d9a50e8 construction uses the P2 M Positivity Theory KB Stokes Slices is Compact    ec433d9a50e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L14-L27

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem P2M_PositivityTheory_KB_StokesSlices_isCompact____ec433d9a50e8 (m : ℕ) : IsCompact (Δ m) := by sorry

alias «PositivityTheory».«KB».«StokesSlices».«isCompact_Δ'» := P2M_PositivityTheory_KB_StokesSlices_isCompact____ec433d9a50e8
