-- Prove2me | Theorems.hex_c6.hex_76.Thm_GlobalTheory_TwistTypeDet_detChar_eq_one_of_suppAt
-- name    : GlobalTheory.TwistTypeDet.detChar_eq_one_of_suppAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:41:44.055294+00:00
-- url     : https://prove2.me/theorems/c6764a1e-3326-5344-b336-a7d4bbdc1806
-- title:
--   Twist Type Det: det Char eq one of supp At
-- statement:
--   The Twist Type Det construction uses the det Char eq one of supp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodTwistDetCharEqOneOfSupportedTypePlaces.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodTwistDetCharEqOneOfSupportedTypePlaces.lean#L14-L22

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrame
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTwistDetCharEqOneOfSupportedTypePlaces
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistTypeDet
open Classical

theorem GlobalTheory.TwistTypeDet.detChar_eq_one_of_suppAt : ∀ (D : D7) (S T : HSp D) (B : Base S T), B.Good → S.SigOK → ∀ (A : Type) [CommGroup A] (t : Twist D A), t.Good → B.admitted t.Q → ∀ (u : G0 B.G.Pg T.rank) (κ : GA D T), Lev.IsLevelLift T B.F.βT B.G.levT u κ → SuppAt (idem B.G.Pg) T κ → detChar T t.chi κ = 1 := by sorry
