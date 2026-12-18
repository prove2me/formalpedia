-- Prove2me | Theorems.hex_75.hex_af.Thm_GlobalTheory_GoodFirst_goodFTAll_allSt
-- name    : GlobalTheory.GoodFirst.goodFTAll_allSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:44:29.947783+00:00
-- url     : https://prove2.me/theorems/75af4bc5-c62c-5d70-a7bc-a794dbf824b4
-- title:
--   Good First: good FTAll all St
-- statement:
--   The Good First construction uses the good FTAll all St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodFiberTypesAll.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodFiberTypesAll.lean#L39-L46

import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_ed.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelsOfDepthZeroStatement
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameParameterCoupled
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateVectorInSubspaceStatement
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
import Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
import Definitions.hex_27.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodFiberTypesAll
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
open GlobalTheory GlobalTheory.GoodFirst
set_option maxHeartbeats 2000000

theorem GlobalTheory.GoodFirst.goodFTAll_allSt : PrN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, AllSt fun _ _ _ _ _ _ x => LA hL x → GoodFTAll (Dof x) := by sorry
