-- Prove2me | Theorems.hex_79.hex_ac.Thm_GlobalTheory_AscFin_ProjTgt_antiDiagonalEpsilonGramMatrix_rev_castLE_apply
-- name    : GlobalTheory.AscFin.ProjTgt.antiDiagonalEpsilonGramMatrix_rev_castLE_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:58:20.838782+00:00
-- url     : https://prove2.me/theorems/79ac7c19-d47f-519f-b337-9c6583c9f5ac
-- title:
--   Proj Tgt: anti Diagonal Epsilon Gram Matrix rev cast LE apply
-- statement:
--   The Proj Tgt construction uses the anti Diagonal Epsilon Gram Matrix rev cast LE apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L138-L143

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
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ} {ε : D.host.E}

theorem GlobalTheory.AscFin.ProjTgt.antiDiagonalEpsilonGramMatrix_rev_castLE_apply (h : ρ ≤ c) (h2 : 2 * ρ ≤ c) (p : Fin ρ) (q : Fin c) :
    antiDiagonalSignGramMatrix c ε (Fin.castLE h p).rev q = if q = Fin.castLE h p then 1 else 0 := by sorry
