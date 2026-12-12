-- Prove2me | Theorems.hex_b0.hex_18.Thm_GlobalTheory_AscFin_EndsPf_Chr_simpleSum_scaled
-- name    : GlobalTheory.AscFin.EndsPf.Chr.simpleSum_scaled
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:47:40.713+00:00
-- url     : https://prove2.me/theorems/b018e378-d608-5912-adb7-9d0e1ee1544e
-- title:
--   Chr: simple Sum scaled
-- statement:
--   The Chr construction uses the simple Sum scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L117-L127

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf GlobalTheory.AscFin.EndsPf.Chr
open GlobalTheory.RowChain
variable {D : D7}

theorem GlobalTheory.AscFin.EndsPf.Chr.simpleSum_scaled {ρ : ℕ} (T : Mx D ρ ρ) (b : Fin ρ → AE D) :
    upSum (1 + (diagonal fun a : Fin ρ => incA D ((-D.host.xi0) ^ (a.1 + 1))⁻¹) ⬝ T ⬝
        (diagonal fun a : Fin ρ => incA D ((-D.host.xi0) ^ (a.1 + 1)))) +
      ell D ρ ⬝ᵥ (incA D ((-D.host.xi0) ^ (ρ + 1)) •
        ((diagonal fun a : Fin ρ => incA D ((-D.host.xi0) ^ (a.1 + 1))⁻¹) *ᵥ b)) =
      -GlobalTheory.BesselChar.superSum (fun _ => incA D D.host.xi0) T b := by sorry
