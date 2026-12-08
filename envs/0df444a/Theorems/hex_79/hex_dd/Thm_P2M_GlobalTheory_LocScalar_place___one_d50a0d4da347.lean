-- Prove2me | Theorems.hex_79.hex_dd.Thm_P2M_GlobalTheory_LocScalar_place___one_d50a0d4da347
-- name    : P2M_GlobalTheory_LocScalar_place___one_d50a0d4da347
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:21:07.82439+00:00
-- url     : https://prove2.me/theorems/79dd3393-868e-53f6-aa12-0aceae6fa761
-- title:
--   P2 M Global Theory Loc Scalar place   one d50a0d4da347: P2 M Global Theory Loc Scalar place   one d50a0d4da347
-- statement:
--   The P2 M Global Theory Loc Scalar place   one d50a0d4da347 construction uses the P2 M Global Theory Loc Scalar place   one d50a0d4da347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLocalSupportedScalarComponent.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLocalSupportedScalarComponent.lean#L18-L21

import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_db.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLocalSupportedScalarComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocScalar

theorem P2M_GlobalTheory_LocScalar_place___one_d50a0d4da347 {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : Place D k) : p.ι 1 = p.e := by sorry

alias «GlobalTheory».«LocScalar».«place_ι_one» := P2M_GlobalTheory_LocScalar_place___one_d50a0d4da347
