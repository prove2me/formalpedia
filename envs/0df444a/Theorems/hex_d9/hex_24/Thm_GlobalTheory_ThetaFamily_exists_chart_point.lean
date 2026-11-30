-- Prove2me | Theorems.hex_d9.hex_24.Thm_GlobalTheory_ThetaFamily_exists_chart_point
-- name    : GlobalTheory.ThetaFamily.exists_chart_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:22.343559+00:00
-- url     : https://prove2.me/theorems/d9245cac-2277-566e-b583-9e0682438f15
-- title:
--   Theta Family: exists chart point
-- statement:
--   The Theta Family construction uses the exists chart point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L54-L56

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
variable {y : Sp ℂ ⟶ S} {e : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ θ' : (Fin g → ℂ) → ℂ} {fr : L.L.ι → (Fin g → ℂ) → ℂ}

theorem GlobalTheory.ThetaFamily.exists_chart_point (L : RigLB G) (x : Sp ℂ ⟶ G.left) : ∃ j, ⊤ ≤ x ⁻¹ᵁ L.L.U j := by sorry
