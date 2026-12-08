-- Prove2me | Theorems.hex_ac.hex_64.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_mem_depLat
-- name    : GlobalTheory.AscFin.ProjTgt.rat_mul_mem_depLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:57:03.907204+00:00
-- url     : https://prove2.me/theorems/ac640c27-9b7f-52bd-b213-9755fd22c62d
-- title:
--   Proj Tgt: rat mul mem dep Lat
-- statement:
--   The Proj Tgt construction uses the rat mul mem dep Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L73-L81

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
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.AscFin.ProjTgt.rat_mul_mem_depLat (p : Pair T) (M : Matrix (Fin (G.pT p).rank) (Fin (G.pT p).rank) D.host.E)
    (hM : ∀ t ∈ G.latT p, M *ᵥ t ∈ G.latT p) {u : WO (G.pS p) (G.pT p)} (hu : u ∈ depLat G p) :
    HMul.hMul (α := Mx D (G.pT p).rank (G.pT p).rank) (β := WO (G.pS p) (G.pT p)) (rat M) u ∈ depLat G p := by sorry
