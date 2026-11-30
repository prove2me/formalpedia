-- Prove2me | Theorems.hex_8e.hex_70.Thm_GlobalTheory_ThetaPoint_isThetaFrame_of_fibre
-- name    : GlobalTheory.ThetaPoint.isThetaFrame_of_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:01:18.776124+00:00
-- url     : https://prove2.me/theorems/8e70c107-08ae-5e50-abe3-338c25c551f0
-- title:
--   Theta Point: is Theta Frame of fibre
-- statement:
--   The Theta Point construction uses the is Theta Frame of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L43-L66

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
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
open GlobalTheory GlobalTheory.ThetaPoint
open Matrix ReciprocityTheory.PTheta CanTh
variable {X Y : Scheme.{0}}
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] (L : RigLB G) (b₀ : Fin m → ℂ)
  (y : (Fin m → ℂ) → (Sp ℂ ⟶ S)) (e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left))
  (θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ) (x : (Fin g → ℂ) → (Sp ℂ ⟶ pullback G.hom (y b₀)))

theorem GlobalTheory.ThetaPoint.isThetaFrame_of_fibre (h₁ : ∀ z, x z ≫ pullback.fst _ _ = e b₀ z) (h₂ : ∀ z, x z ≫ pullback.snd _ _ = 𝟙 _)
    {fr : (L.L.pull (pullback.fst G.hom (y b₀))).ι → (Fin g → ℂ) → ℂ} (hfr : IsHolFrame _ x fr)
    (hrig : ∀ j, ⊤ ≤ e b₀ 0 ⁻¹ᵁ L.L.U j → fr (fun _ => j) 0 =
      valAt' (y b₀) ((L.L.pull (eSec G)).U (fun _ => j)) (L.rig.s (fun _ => j)).val)
    (hs : IsSecFn _ x fr (θ b₀)) : IsThetaFrame L {b₀} y e θ := by sorry
