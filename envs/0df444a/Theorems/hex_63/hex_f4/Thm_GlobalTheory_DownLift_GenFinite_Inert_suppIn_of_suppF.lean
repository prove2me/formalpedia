-- Prove2me | Theorems.hex_63.hex_f4.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppIn_of_suppF
-- name    : GlobalTheory.DownLift.GenFinite.Inert.suppIn_of_suppF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:30:43.504618+00:00
-- url     : https://prove2.me/theorems/63f4a9a3-f514-547a-ac2b-f311dd9933ce
-- title:
--   Inert: supp In of supp F
-- statement:
--   The Inert construction uses the supp In of supp F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L355-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L355-L362

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_4b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalPairActsOnVacuaByHeisenbergComb
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweUnramifiedAllVacua
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnramifiedLocalPairOfInertWeilDatum
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
open GlobalTheory.SplitScalar GlobalTheory.FinWeilO GlobalTheory.IdemSupport
variable {D : D7}

theorem GlobalTheory.DownLift.GenFinite.Inert.suppIn_of_suppF {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ Sb)
    {V : HSp D} {g : GA D V} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε)
    (h : SuppF V (algebraMap (AF D.host.F) (AE D) ε) g) : SuppIn Sb V g := by sorry
