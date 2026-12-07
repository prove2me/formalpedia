-- Prove2me | Theorems.hex_c6.hex_a9.Thm_GlobalTheory_AscFin_ProjTgt_sum_mem_sumLat
-- name    : GlobalTheory.AscFin.ProjTgt.sum_mem_sumLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:53.93357+00:00
-- url     : https://prove2.me/theorems/c6a9efbc-191c-5c74-9458-d52adfa11105
-- title:
--   Proj Tgt: sum mem sum Lat
-- statement:
--   The Proj Tgt construction uses the sum mem sum Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L124-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L124-L136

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

theorem GlobalTheory.AscFin.ProjTgt.sum_mem_sumLat {n k l : ℕ} (M : Matrix (Fin n) (Fin l) D.host.E) (Λ : Submodule (𝓞 D.host.E) (Fin l → D.host.E))
    (a : Matrix (Fin n) (Fin c) D.host.E) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (f : Fin k → Fin c)
    (u : Fin c → D.host.E) (hu : ∀ q, u q ∈ 𝔟 q) : (fun i => ∑ p, a i (f p) * u (f p)) ∈ sumLat M Λ a 𝔟 := by sorry
