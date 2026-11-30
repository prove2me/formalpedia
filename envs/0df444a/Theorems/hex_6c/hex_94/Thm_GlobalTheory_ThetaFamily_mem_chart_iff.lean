-- Prove2me | Theorems.hex_6c.hex_94.Thm_GlobalTheory_ThetaFamily_mem_chart_iff
-- name    : GlobalTheory.ThetaFamily.mem_chart_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:36:47.380315+00:00
-- url     : https://prove2.me/theorems/6c94e625-6a09-4681-a599-8625c51db8f2
-- title:
--   Theta Family: mem chart iff
-- statement:
--   The Theta Family construction uses the mem chart iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFibreFrameOfMemClosure.lean#L101-L103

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
variable {B : Set (Fin m → ℂ)} {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)} {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
  {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ}

theorem GlobalTheory.ThetaFamily.mem_chart_iff {x : Sp ℂ ⟶ G.left} {u : Sp ℂ ⟶ S} (h : x ≫ G.hom = u) (V : S.Opens) (U : G.left.Opens) :
    ⊤ ≤ x ⁻¹ᵁ (G.hom ⁻¹ᵁ V ⊓ U) ↔ ⊤ ≤ u ⁻¹ᵁ V ∧ ⊤ ≤ x ⁻¹ᵁ U := by sorry
