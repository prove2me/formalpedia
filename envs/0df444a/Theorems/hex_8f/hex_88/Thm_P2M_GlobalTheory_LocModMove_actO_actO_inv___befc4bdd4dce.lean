-- Prove2me | Theorems.hex_8f.hex_88.Thm_P2M_GlobalTheory_LocModMove_actO_actO_inv___befc4bdd4dce
-- name    : P2M_GlobalTheory_LocModMove_actO_actO_inv___befc4bdd4dce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:24:36.89054+00:00
-- url     : https://prove2.me/theorems/8f88c581-f93e-5120-ad49-18b89cb084eb
-- title:
--   P2 M Global Theory Loc Mod Move act O act O inv   befc4bdd4dce: P2 M Global Theory Loc Mod Move act O act O inv   befc4bdd4dce
-- statement:
--   The P2 M Global Theory Loc Mod Move act O act O inv   befc4bdd4dce construction uses the P2 M Global Theory Loc Mod Move act O act O inv   befc4bdd4dce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsLocalModelCreationWeilActionMovedFrames.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsLocalModelCreationWeilActionMovedFrames.lean#L36-L40

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_39.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocalModelCreationWeilActionMovedFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.StepData NumberField
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocModMove
variable {D : D7}

theorem P2M_GlobalTheory_LocModMove_actO_actO_inv___befc4bdd4dce {S T : HSp D} (g : GA D S) (h : GA D T) (y : WO S T) :
    actO S T g h (actO S T g⁻¹ h⁻¹ y) = y := by sorry

alias «GlobalTheory».«LocModMove».«actO_actO_inv''» := P2M_GlobalTheory_LocModMove_actO_actO_inv___befc4bdd4dce
