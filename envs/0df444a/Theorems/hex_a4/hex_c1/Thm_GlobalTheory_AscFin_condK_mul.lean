-- Prove2me | Theorems.hex_a4.hex_c1.Thm_GlobalTheory_AscFin_condK_mul
-- name    : GlobalTheory.AscFin.condK_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:30:08.463072+00:00
-- url     : https://prove2.me/theorems/a4c11670-5701-51ee-845b-c0394f49dc34
-- title:
--   Asc Fin: cond K mul
-- statement:
--   The Asc Fin construction uses the cond K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsAuxiliaryVectorWittDec.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsAuxiliaryVectorWittDec.lean#L129-L131

import Mathlib
import Definitions.hex_6c.hex_73.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TowerEx
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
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
open GlobalTheory GlobalTheory.AscFin
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S : HSp D} {LS : Lat S} {P : GlobalTheory.FinPl.Pl D → Prop}
variable {V₀ W W₀ : HSp D} {ρ σ : ℕ} {dW : HypDec W W₀ σ} {p : Pieces V₀ W W₀ ρ σ} {x : Mx D W.rank ρ} {y : Mx D V₀.rank σ}
  {LW : Lat W} {h κ : GA D W}

theorem GlobalTheory.AscFin.condK_mul (hκ : InK W LW P κ) : CondK dW p x y ψ LW P (h * κ) ↔ CondK dW p x y ψ LW P h := by sorry
