-- Prove2me | Theorems.hex_a1.hex_a1.Thm_GlobalTheory_AscFin_ProjTgt_qY_mul_a
-- name    : GlobalTheory.AscFin.ProjTgt.qY_mul_a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:56.783024+00:00
-- url     : https://prove2.me/theorems/a1a113a3-369c-51b2-b9c8-61b1c2703f9e
-- title:
--   Proj Tgt: q Y mul a
-- statement:
--   The Proj Tgt construction uses the q Y mul a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L183-L188

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ} {ε : D.host.E} (a : HermitianOrthogonalExtensionData A B c ε) (d : HypDec B B₀ ρ) (h : ρ ≤ c) (h2 : 2 * ρ ≤ c)
  (s : Fin ρ → D.host.E)
include h2

theorem GlobalTheory.AscFin.ProjTgt.qY_mul_a (he : d.e = colsOf a.a (Fin.castLE h) fun p => (-D.host.xi0) ^ (p.1 + 1)) :
    d.qY * a.a = Matrix.of fun p q => star ((-D.host.xi0) ^ (p.1 + 1)) * (if q = (Fin.castLE h p).rev then 1 else 0) := by sorry
