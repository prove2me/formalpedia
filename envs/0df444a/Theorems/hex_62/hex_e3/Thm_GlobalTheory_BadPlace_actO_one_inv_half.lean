-- Prove2me | Theorems.hex_62.hex_e3.Thm_GlobalTheory_BadPlace_actO_one_inv_half
-- name    : GlobalTheory.BadPlace.actO_one_inv_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:37.46022+00:00
-- url     : https://prove2.me/theorems/62e332d4-6e78-5724-a0bb-4274bdf84197
-- title:
--   Bad Place: act O one inv half
-- statement:
--   The Bad Place construction uses the act O one inv half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoefficientVanishesOffLevelGroupAtBadPrime.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoefficientVanishesOffLevelGroupAtBadPrime.lean#L25-L56

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftVectorSchroedingerImageAtLevelPrimeStatement
import Definitions.hex_d7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaHalfSpaceDatumTranslateDisjointSupportStatement
import Definitions.hex_43.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupportStatement
import Definitions.hex_94.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientVanishesOffLevelGroupAtBadPrime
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
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
noncomputable section
open GlobalTheory GlobalTheory.BadPlace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.BadPlace.actO_one_inv_half {D : D7} {S T : HSp D} {e f : AE D} (hef : e * f = e) {γ : GA D T}
    (hγ : GlobalTheory.RawLift.TrivAt T f γ) {y : WO S T} (hy : IsHalf e y) : actO S T 1 γ⁻¹ y = y := by sorry
