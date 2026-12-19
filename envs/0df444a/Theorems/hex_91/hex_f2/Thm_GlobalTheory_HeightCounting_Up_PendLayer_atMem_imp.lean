-- Prove2me | Theorems.hex_91.hex_f2.Thm_GlobalTheory_HeightCounting_Up_PendLayer_atMem_imp
-- name    : GlobalTheory.HeightCounting.Up.PendLayer.atMem_imp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:36:09.720681+00:00
-- url     : https://prove2.me/theorems/91f22818-5937-534b-bb39-33bc819d291e
-- title:
--   Pend Layer: at Mem imp
-- statement:
--   The Pend Layer construction uses the at Mem imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DepthZeroEigenSpanAdmissible.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DepthZeroEigenSpanAdmissible.lean#L28-L31

import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCanonicalModuleSuccessor
import Definitions.hex_16.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCount
import Definitions.hex_0f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralLocalStableIntegralStatement
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySizesCongruencesHostFactsColumnChoices
import Definitions.hex_36.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiedRealizationPlace
import Definitions.hex_bc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLResidueTypePrimeDvdCardTypeGroup
import Definitions.hex_77.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerTer
import Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerBis
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DepthZeroEigenSpanAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.PendLayer
variable {hL : GlobalTheory.Published.LocalLanglandsGL}

theorem GlobalTheory.HeightCounting.Up.PendLayer.atMem_imp {p q : LayP hL} (h : AtMem hL p)
    (hpq : ∀ K B f T w Z Wt p0 t nch n c, p K B f T w Z Wt p0 t nch n c → q K B f T w Z Wt p0 t nch n c) : AtMem hL q := by sorry
