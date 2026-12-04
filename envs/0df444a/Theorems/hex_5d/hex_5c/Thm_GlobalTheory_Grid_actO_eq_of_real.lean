-- Prove2me | Theorems.hex_5d.hex_5c.Thm_GlobalTheory_Grid_actO_eq_of_real
-- name    : GlobalTheory.Grid.actO_eq_of_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:45:54.636575+00:00
-- url     : https://prove2.me/theorems/5d5c8e95-1612-58e4-95dc-ec05d46a3fcb
-- title:
--   Grid: act O eq of real
-- statement:
--   The Grid construction uses the act O eq of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainStepsAreGridArrows.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainStepsAreGridArrows.lean#L27-L37

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpMulZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFinite
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}

theorem GlobalTheory.Grid.actO_eq_of_real {g : GA D S} {h : GA D T} (hg : g ∈ GinfC S) (hh : h ∈ GinfC T) {x : WO S T}
    (hx : x.map (infPart D) = 0) : actO S T g h x = x := by sorry
