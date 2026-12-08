-- Prove2me | Theorems.hex_4b.hex_51.Thm_GlobalTheory_FlipScalUnit_locK_eq_val_zpow
-- name    : GlobalTheory.FlipScalUnit.locK_eq_val_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:01:31.146985+00:00
-- url     : https://prove2.me/theorems/4b51acf4-6db4-5df7-97e2-020fe434c38b
-- title:
--   Flip Scal Unit: loc K eq val zpow
-- statement:
--   The Flip Scal Unit construction uses the loc K eq val zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipScalarMemCoefficientRingAuxiliaryLevel.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipScalarMemCoefficientRingAuxiliaryLevel.lean#L22-L42

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSupportedClassScalarMemValuationRing
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeCharSplitSupportedEqProdResidue
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarMemCoefficientRingAuxiliaryLevel
import Theorems.hex_e7.hex_67.Thm_GlobalTheory_CharUnramVal_locK_eq_val_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FlipScalUnit
open Formalism.L2.Host

theorem GlobalTheory.FlipScalUnit.locK_eq_val_zpow {L : Type} [Field L] [NumberField L] (χ : HChar L) (R : HeightOneSpectrum (𝓞 L))
    (hR : χ.UnrAt R) (m : Lˣ) : χ.locK R m = χ.val R ^ ordF R m := by sorry
