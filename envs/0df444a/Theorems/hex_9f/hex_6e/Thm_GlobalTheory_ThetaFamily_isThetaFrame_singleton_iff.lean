-- Prove2me | Theorems.hex_9f.hex_6e.Thm_GlobalTheory_ThetaFamily_isThetaFrame_singleton_iff
-- name    : GlobalTheory.ThetaFamily.isThetaFrame_singleton_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:05:06.836314+00:00
-- url     : https://prove2.me/theorems/9f6e9186-dea4-4acd-b303-91a5883239ff
-- title:
--   Theta Family: is Theta Frame singleton iff
-- statement:
--   The Theta Family construction uses the is Theta Frame singleton iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L35-L48

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}

theorem GlobalTheory.ThetaFamily.isThetaFrame_singleton_iff {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)}
    {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ} {b : Fin m → ℂ} :
    IsThetaFrame L {b} y e θ ↔ ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr := by sorry
