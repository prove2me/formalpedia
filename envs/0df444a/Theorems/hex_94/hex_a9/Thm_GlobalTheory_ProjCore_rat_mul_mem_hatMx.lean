-- Prove2me | Theorems.hex_94.hex_a9.Thm_GlobalTheory_ProjCore_rat_mul_mem_hatMx
-- name    : GlobalTheory.ProjCore.rat_mul_mem_hatMx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:06:40.676761+00:00
-- url     : https://prove2.me/theorems/94a92799-76ce-54e7-8f6e-d92d52e7ca53
-- title:
--   Proj Core: rat mul mem hat Mx
-- statement:
--   The Proj Core construction uses the rat mul mem hat Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OrthogonalProjectionPreservesDepthLattice.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OrthogonalProjectionPreservesDepthLattice.lean#L22-L44

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_cb.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionFunctionIncZero
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualOrthAt
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalProjectionPreservesDepthLattice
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
open GlobalTheory GlobalTheory.ProjCore
variable {D : D7}

theorem GlobalTheory.ProjCore.rat_mul_mem_hatMx {m n : ℕ} {ΛS : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} (M : Matrix (Fin m) (Fin m) D.host.E)
    (hM : ∀ y ∈ ΛT, M *ᵥ y ∈ ΛT) (I : Ideal (𝓞 D.host.E)) {z : Mx D m n} (hz : z ∈ hatMx (I • homLat ΛS ΛT)) :
    (rat M : Mx D m m) ⬝ z ∈ hatMx (I • homLat ΛS ΛT) := by sorry
