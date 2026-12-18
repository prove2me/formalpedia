-- Prove2me | Theorems.hex_d2.hex_19.Thm_GlobalTheory_KerLatS_charts_read_step
-- name    : GlobalTheory.KerLatS.charts_read_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:48.484482+00:00
-- url     : https://prove2.me/theorems/d219070a-afed-5f79-acd6-a44fd99c8fba
-- title:
--   Ker Lat S: charts read step
-- statement:
--   The Ker Lat S construction uses the charts read step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueChainsKernelDatumSourceSideLattice.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueChainsKernelDatumSourceSideLattice.lean#L23-L34

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepChartsStatement
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainMiddleStageChartsJoinedMemberStatement
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_04.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZeroStatement
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeLocalBasisIffUnimodularCompanionStatement
import Definitions.hex_b8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexValueDetShiftMulRatSpanStatement
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsLatticeAtClassIffTwistedPolynomialStatement
import Definitions.hex_cb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueChainsKernelDatumSourceSideLattice
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.KerLatS

theorem GlobalTheory.KerLatS.charts_read_step {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (hPins : TC.Pins B X) (l : I.Laws)
    (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (him : i < B.R.m) :
    ∃ (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch)
      (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
        (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))), I.ReadsK l Z u a i hi chOf K := by sorry
