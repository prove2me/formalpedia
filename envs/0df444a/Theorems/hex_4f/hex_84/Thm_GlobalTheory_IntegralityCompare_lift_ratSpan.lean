-- Prove2me | Theorems.hex_4f.hex_84.Thm_GlobalTheory_IntegralityCompare_lift_ratSpan
-- name    : GlobalTheory.IntegralityCompare.lift_ratSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:17:04.116216+00:00
-- url     : https://prove2.me/theorems/4f8451fe-f899-5959-9786-f2cde194d25c
-- title:
--   Integrality Compare: lift rat Span
-- statement:
--   The Integrality Compare construction uses the lift rat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIffIntegralWeylCoordinates.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIffIntegralWeylCoordinates.lean#L29-L40

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_0c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalTwSubK
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_fd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicFormFnInvIffTwistedSubstitutionMemStatement
import Definitions.hex_bc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnitStatement
import Definitions.hex_4c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIffStatement
import Definitions.hex_c8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralSpanIffPadicWeylDualLatticeStatement
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedEmbeddingMatrixSubstitutionMemRatSpanStatement
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBasisChangeIntegralUnitDetStatement
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainStepWeightArithmeticStatement
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedSourceValueReadInChangedBasesStatement
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeIffIntegralWeylCoordinates
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory.IntegralityCompare
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare

theorem GlobalTheory.IntegralityCompare.lift_ratSpan (D : D7) {n : ℕ} (lam : D.what₂.Tau → DomWeight n) (P0 : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ) :
    P0 ∈ Formalism.L2.Forms.RatSpan D lam → ∃ R0 : MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL,
      MvPolynomial.map D.what₂.embLL R0 = P0 := by sorry
