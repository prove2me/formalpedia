-- Prove2me | Theorems.hex_ad.hex_d2.Thm_GlobalTheory_AscFin_ProjTgt_qX_mul_a
-- name    : GlobalTheory.AscFin.ProjTgt.qX_mul_a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:46.528412+00:00
-- url     : https://prove2.me/theorems/add28bac-0366-5dea-a649-161a0b5ca9d8
-- title:
--   Proj Tgt: q X mul a
-- statement:
--   The Proj Tgt construction uses the q X mul a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L169-L174

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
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

theorem GlobalTheory.AscFin.ProjTgt.qX_mul_a (he' : d.e' = colsOf a.a (fun p => (Fin.castLE h p).rev) s) :
    d.qX * a.a = Matrix.of fun p q => star (s p) * (if q = Fin.castLE h p then 1 else 0) := by sorry
