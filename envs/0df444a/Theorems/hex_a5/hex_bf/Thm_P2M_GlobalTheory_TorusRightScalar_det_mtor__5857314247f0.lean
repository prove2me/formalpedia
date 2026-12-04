-- Prove2me | Theorems.hex_a5.hex_bf.Thm_P2M_GlobalTheory_TorusRightScalar_det_mtor__5857314247f0
-- name    : P2M_GlobalTheory_TorusRightScalar_det_mtor__5857314247f0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:32.09348+00:00
-- url     : https://prove2.me/theorems/a5bfa166-f57e-5e85-be8b-e86f0b5edc81
-- title:
--   P2 M Global Theory Torus Right Scalar det mtor  5857314247f0: P2 M Global Theory Torus Right Scalar det mtor  5857314247f0
-- statement:
--   The P2 M Global Theory Torus Right Scalar det mtor  5857314247f0 construction uses the P2 M Global Theory Torus Right Scalar det mtor  5857314247f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNegIndic.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumNegIndic.lean#L9-L18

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

theorem P2M_GlobalTheory_TorusRightScalar_det_mtor__5857314247f0 {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ) :
    GeneralLinearGroup.det (mtor ϖ e : GL (A ⊕ D) k) = ϖ ^ ∑ i, e i := by sorry

alias «GlobalTheory».«TorusRightScalar».«det_mtor'» := P2M_GlobalTheory_TorusRightScalar_det_mtor__5857314247f0
