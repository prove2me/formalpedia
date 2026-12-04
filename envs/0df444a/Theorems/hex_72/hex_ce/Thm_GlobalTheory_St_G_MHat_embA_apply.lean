-- Prove2me | Theorems.hex_72.hex_ce.Thm_GlobalTheory_St_G_MHat_embA_apply
-- name    : GlobalTheory.St.G.MHat.embA_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:18.176971+00:00
-- url     : https://prove2.me/theorems/72ce7b30-3811-5f63-8d3b-41ba73d0192c
-- title:
--   MHat: emb A apply
-- statement:
--   The MHat construction uses the emb A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicColumnLatticeEqSpanPartTransportedFrame.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicColumnLatticeEqSpanPartTransportedFrame.lean#L91-L95

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralFiniteAdeleIsoCommutesWithConjugationStatement
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
import Definitions.hex_e6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeConcreteDataEqAdelicSpanStatement
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeSelfDualIsFullRankStatement
import Definitions.hex_9a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.MHat
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {D : D7}

theorem GlobalTheory.St.G.MHat.embA_apply (X : HidaSetting D) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
    (x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] Ad D.host.F) (i : Fin X.B.I.n) :
    embA X wt ιA x i = ∑ j, ιA.symm (x j) * Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.crd (qFr wt j) i) := by sorry
