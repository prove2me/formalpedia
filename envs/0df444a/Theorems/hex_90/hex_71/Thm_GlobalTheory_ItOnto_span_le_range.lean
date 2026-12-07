-- Prove2me | Theorems.hex_90.hex_71.Thm_GlobalTheory_ItOnto_span_le_range
-- name    : GlobalTheory.ItOnto.span_le_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:10.753493+00:00
-- url     : https://prove2.me/theorems/9071ce5e-b01b-568d-8201-36e5e006f9b8
-- title:
--   It Onto: span le range
-- statement:
--   The It Onto construction uses the span le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KFiniteSpanLeSpanRealIntertwinerValues.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KFiniteSpanLeSpanRealIntertwinerValues.lean#L27-L33

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealIntertwinerValuesKFiniteStatement
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
import Definitions.hex_46.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralForm
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InclTprodUpdate
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteVectorsDiscreteSeriesSmoothAbsolutelyIrreStatement
import Definitions.hex_cb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleStaStatement
import Definitions.hex_4b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealIntertwinerNeZeroKFiniteTensorStatement
import Definitions.hex_76.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteSpanLeSpanRealIntertwinerValues
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ItOnto
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin maxCpt)
open GlobalTheory.Chain.IoLift

theorem GlobalTheory.ItOnto.span_le_range {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (h : KSm M) :
    Submodule.span ℂ {w : SmT M | ∃ v : M.Vec, (∀ τ, (v τ : M.H τ) ∈ GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.kfin M τ) ∧
      w = PiTensorProduct.tprod ℂ v} ≤ LinearMap.range (inclK h) := by sorry
