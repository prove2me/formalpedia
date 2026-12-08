-- Prove2me | Theorems.hex_a8.hex_10.Thm_GlobalTheory_FlipScalUnit_char_flipDet
-- name    : GlobalTheory.FlipScalUnit.char_flipDet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:02:02.701733+00:00
-- url     : https://prove2.me/theorems/a810c5c8-e7c9-509e-b162-41ec12785ca5
-- title:
--   Flip Scal Unit: char flip Det
-- statement:
--   The Flip Scal Unit construction uses the char flip Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipScalarMemCoefficientRingAuxiliaryLevel.lean#L47-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlipScalarMemCoefficientRingAuxiliaryLevel.lean#L47-L117

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSupportedClassScalarMemValuationRing
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeCharSplitSupportedEqProdResidue
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarMemCoefficientRingAuxiliaryLevel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open Formalism.L2.JoinChr
set_option maxHeartbeats 800000

theorem GlobalTheory.FlipScalUnit.char_flipDet {D : D7} (c : (AE D)ˣ →* Circle) (χ : HChar D.host.E) (hc : ChrEq c χ)
    (T : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D) (he : IsIdemSum e T) (m : D.host.Eˣ) (x : (AE D)ˣ)
    (hx : (x : AE D) * (e * incA D (m : D.host.E) + (1 - e)) = 1) :
    ((c x : Circle) : ℂ) = ∏ R ∈ T, ((χ.locK R m⁻¹ : ℂˣ) : ℂ) := by sorry
