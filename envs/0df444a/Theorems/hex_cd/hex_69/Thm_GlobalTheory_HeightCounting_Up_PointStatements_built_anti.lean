-- Prove2me | Theorems.hex_cd.hex_69.Thm_GlobalTheory_HeightCounting_Up_PointStatements_built_anti
-- name    : GlobalTheory.HeightCounting.Up.PointStatements.built_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T07:48:42.616334+00:00
-- url     : https://prove2.me/theorems/cd696885-1fe1-533e-8a24-6cb4f137620d
-- title:
--   Point Statements: built anti
-- statement:
--   The Point Statements construction uses the built anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointStatementsOfPublished.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointStatementsOfPublished.lean#L30-L33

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
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
variable {D : D7} {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} {M : MtFam D} {C : NChoice D}
  {tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E}

theorem GlobalTheory.HeightCounting.Up.PointStatements.built_anti {big big' : D.what₂.places.Pl → Finset ℂ} {L : LocAll (lay0 D)} (h : ∀ w, big' w ⊆ big w)
    (hb : GlobalTheory.CoefDuty.Built A M C tup big L) : GlobalTheory.CoefDuty.Built A M C tup big' L := by sorry
