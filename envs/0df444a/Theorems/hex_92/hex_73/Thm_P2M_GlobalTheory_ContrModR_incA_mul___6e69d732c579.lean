-- Prove2me | Theorems.hex_92.hex_73.Thm_P2M_GlobalTheory_ContrModR_incA_mul___6e69d732c579
-- name    : P2M_GlobalTheory_ContrModR_incA_mul___6e69d732c579
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:45:44.44476+00:00
-- url     : https://prove2.me/theorems/92736fc4-c992-5423-bfc4-877fd1fcda01
-- title:
--   P2 M Global Theory Contr Mod R inc A mul   6e69d732c579: P2 M Global Theory Contr Mod R inc A mul   6e69d732c579
-- statement:
--   The P2 M Global Theory Contr Mod R inc A mul   6e69d732c579 construction uses the P2 M Global Theory Contr Mod R inc A mul   6e69d732c579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaContractionIsLocalModelSecondVariable.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaContractionIsLocalModelSecondVariable.lean#L18-L23

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSuperpositionTargetOrthSummand
import Definitions.hex_cb.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIsLocalModelSecondVariable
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
open GlobalTheory GlobalTheory.ContrModR
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)

theorem P2M_GlobalTheory_ContrModR_incA_mul___6e69d732c579 (b : D.host.E) (x : k) : incA D b * p.ι x = p.ι (p.pr b * x) := by sorry

alias «GlobalTheory».«ContrModR».«incA_mul_ι» := P2M_GlobalTheory_ContrModR_incA_mul___6e69d732c579
