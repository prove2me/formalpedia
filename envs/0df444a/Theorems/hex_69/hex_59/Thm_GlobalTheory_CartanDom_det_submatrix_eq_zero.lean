-- Prove2me | Theorems.hex_69.hex_59.Thm_GlobalTheory_CartanDom_det_submatrix_eq_zero
-- name    : GlobalTheory.CartanDom.det_submatrix_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:19.369318+00:00
-- url     : https://prove2.me/theorems/6959ed90-e881-5693-9ef6-8650c25228e3
-- title:
--   Cartan Dom: det submatrix eq zero
-- statement:
--   The Cartan Dom construction uses the det submatrix eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceLocalField.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceLocalField.lean#L88-L94

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardValLt
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalField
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
open GlobalTheory GlobalTheory.CartanDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CartanDom.det_submatrix_eq_zero {m ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix m m k) (f h : ι → m)
    (hf : ¬ Function.Injective f) : (M.submatrix f h).det = 0 := by sorry
