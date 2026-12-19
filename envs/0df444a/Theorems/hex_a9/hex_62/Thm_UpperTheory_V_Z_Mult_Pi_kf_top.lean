-- Prove2me | Theorems.hex_a9.hex_62.Thm_UpperTheory_V_Z_Mult_Pi_kf_top
-- name    : UpperTheory.V.Z.Mult.Pi.kf_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:19:03.107558+00:00
-- url     : https://prove2.me/theorems/a962a19b-49b5-5c1a-9ddd-e447aeb214a8
-- title:
--   Pi: kf top
-- statement:
--   The Pi construction uses the kf top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/PiTermAOf.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/PiTermAOf.lean#L107-L116

import Definitions.hex_75.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LiftFactorization
import Definitions.hex_b1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LevelTrAAlt
import Definitions.hex_c9.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_Bridge
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
import Definitions.hex_50.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_PiTermAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.Zero.ConvolutionTheory.EB
open scoped Classical
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Mult UpperTheory.V.Z.Mult.Pi
attribute [local instance] borelG borelF borelA borelH

theorem UpperTheory.V.Z.Mult.Pi.kf_top (h0 : SlotBasic) (h3 : LevTop) (hP : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.Places) (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    IsOpen (Kf E n : Set (GF E n)) ∧ IsCompact (Kf E n : Set (GF E n)) := by sorry
