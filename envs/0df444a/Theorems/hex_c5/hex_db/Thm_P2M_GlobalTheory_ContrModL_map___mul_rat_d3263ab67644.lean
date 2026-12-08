-- Prove2me | Theorems.hex_c5.hex_db.Thm_P2M_GlobalTheory_ContrModL_map___mul_rat_d3263ab67644
-- name    : P2M_GlobalTheory_ContrModL_map___mul_rat_d3263ab67644
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:03:43.806221+00:00
-- url     : https://prove2.me/theorems/c5db7dbe-c6d1-5ac0-8923-e9930588ab7a
-- title:
--   P2 M Global Theory Contr Mod L map   mul rat d3263ab67644: P2 M Global Theory Contr Mod L map   mul rat d3263ab67644
-- statement:
--   The P2 M Global Theory Contr Mod L map   mul rat d3263ab67644 construction uses the P2 M Global Theory Contr Mod L map   mul rat d3263ab67644 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLineContractionThetaFunctionIsLocalModel.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLineContractionThetaFunctionIsLocalModel.lean#L25-L28

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_15.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionSuperpositionOrthogonalSlices
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionThetaFunctionIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.ContrModL
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)

theorem P2M_GlobalTheory_ContrModL_map___mul_rat_d3263ab67644 {a b c : Type} [Fintype b] (M : Matrix a b k) (N : Matrix b c D.host.E) :
    M.map p.ι * N.map (incA D) = (M * N.map p.pr).map p.ι := by sorry

alias «GlobalTheory».«ContrModL».«map_ι_mul_rat» := P2M_GlobalTheory_ContrModL_map___mul_rat_d3263ab67644
