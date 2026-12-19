-- Prove2me | Theorems.hex_d3.hex_d0.Thm_GlobalTheory_HeightCounting_Up_PointStatements_galois_statements_at_of_inputs
-- name    : GlobalTheory.HeightCounting.Up.PointStatements.galois_statements_at_of_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T07:48:39.97504+00:00
-- url     : https://prove2.me/theorems/d3d0a7bf-dc8f-5b18-821d-cb1ca0d0442c
-- title:
--   Point Statements: galois statements at of inputs
-- statement:
--   The Point Statements construction uses the galois statements at of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointStatementsOfPublished.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointStatementsOfPublished.lean#L63-L68

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_05.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisSide
import Definitions.hex_70.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBisTer
import Definitions.hex_16.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsOfInputsAndJumpsStatement
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_11.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigISupEqTopOfSep
import Definitions.hex_0c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedFormOfLocalInputsStatement
import Definitions.hex_52.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MtInputOf
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrredOfCharpolyEq
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleAndLamUsedAllStatesStatement
import Definitions.hex_6e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyInputsAllStatesStatement
import Definitions.hex_2c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointStatementsOfPublished
import Theorems.hex_15.hex_5e.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_dec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec
import Theorems.hex_b5.hex_f7.Thm_Formalism_L2_SG_FixedDecomposition_dec
import Theorems.hex_a6.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_dec
import Theorems.hex_75.hex_2c.Thm_GlobalTheory_TraceIncl_KernelLaws_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open GlobalTheory.HeightCounting.Up.PointStatements

theorem GlobalTheory.HeightCounting.Up.PointStatements.galois_statements_at_of_inputs {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (hPr : GlobalTheory.NRows.Hypotheses₂) (hc : GlobalTheory.Published.HarishChandraFinite)
    (dec : GlobalTheory.Published.CuspRapidDecay) (I : GlobalTheory.NRows.Inputs hL D) (hJ : JumpsCard D.nd D.naut) :
    SumRepresentations.Conclusion41 D ∧ AutomorphicSideWildInertia.ResidualIrreducibleGood D ∧ SumRepresentations.Conclusion42 D ∧ SumRepresentations.ConclusionZ D := by sorry
