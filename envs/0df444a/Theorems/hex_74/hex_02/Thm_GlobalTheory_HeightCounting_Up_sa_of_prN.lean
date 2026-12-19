-- Prove2me | Theorems.hex_74.hex_02.Thm_GlobalTheory_HeightCounting_Up_sa_of_prN
-- name    : GlobalTheory.HeightCounting.Up.sa_of_prN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T23:53:48.432626+00:00
-- url     : https://prove2.me/theorems/7402cfe6-dbd9-5282-a338-f56a9b20c34b
-- title:
--   Up: sa of pr N
-- statement:
--   The Up construction uses the sa of pr N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionToLocalLanglandsA.lean#L37-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionToLocalLanglandsA.lean#L37-L78

import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_fd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesTrueOfRayClassStatement
import Definitions.hex_e4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimeHostIntegralStatement
import Definitions.hex_fa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowDepthOfPrimitiveStatement
import Definitions.hex_07.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmFrameExistsWithJE
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMapRep
import Definitions.hex_6d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FcLargeOfSup
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_16.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportedStateHeckeGaloisStageStatement
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeGaloisStageFitsOfSameCentreActionsStatement
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionToLocalLanglandsA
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
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.Up.sa_of_prN : PrN → PhtCmp → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, SA hL := by sorry
