-- Prove2me | Theorems.hex_94.hex_f7.Thm_GlobalTheory_TorusRightScalar_sum_neg_indic
-- name    : GlobalTheory.TorusRightScalar.sum_neg_indic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:54.836484+00:00
-- url     : https://prove2.me/theorems/94f73009-0c69-5f56-94b4-5912c54b6b53
-- title:
--   Torus Right Scalar: sum neg indic
-- statement:
--   The Torus Right Scalar construction uses the sum neg indic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNegIndic.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNegIndic.lean#L20-L22

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNegIndic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.TorusRightScalar

theorem GlobalTheory.TorusRightScalar.sum_neg_indic {D : Type} [Fintype D] [DecidableEq D] (s : Finset D) :
    ∑ i, (-indic s) i = -(s.card : ℤ) := by sorry
