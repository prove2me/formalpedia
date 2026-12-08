-- Prove2me | Theorems.hex_a5.hex_3b.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_mem_hatMx
-- name    : GlobalTheory.AscFin.ProjTgt.rat_mul_mem_hatMx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:04:22.218497+00:00
-- url     : https://prove2.me/theorems/a53b8a9b-84cb-5b8c-a69b-b3084b22313d
-- title:
--   Proj Tgt: rat mul mem hat Mx
-- statement:
--   The Proj Tgt construction uses the rat mul mem hat Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittTargetProjections.lean#L50-L69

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

theorem GlobalTheory.AscFin.ProjTgt.rat_mul_mem_hatMx {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} (𝔪 : Ideal (𝓞 D.host.E)) (M : Matrix (Fin m) (Fin m) D.host.E)
    (hM : ∀ t ∈ Λ', M *ᵥ t ∈ Λ') {u : Mx D m n} (hu : u ∈ hatMx (𝔪 • homLat Λ Λ')) :
    HMul.hMul (α := Mx D m m) (β := Mx D m n) (rat M) u ∈ hatMx (𝔪 • homLat Λ Λ') := by sorry
