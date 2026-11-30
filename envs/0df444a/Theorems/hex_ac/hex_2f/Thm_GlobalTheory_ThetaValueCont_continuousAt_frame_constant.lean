-- Prove2me | Theorems.hex_ac.hex_2f.Thm_GlobalTheory_ThetaValueCont_continuousAt_frame_constant
-- name    : GlobalTheory.ThetaValueCont.continuousAt_frame_constant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:49.897975+00:00
-- url     : https://prove2.me/theorems/ac2f75cc-f3da-500f-823f-119253913b57
-- title:
--   Theta Value Cont: continuous At frame constant
-- statement:
--   The Theta Value Cont construction uses the continuous At frame constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ContinuousOnThetaFrameValueHolomorphicFamily.lean#L104-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ContinuousOnThetaFrameValueHolomorphicFamily.lean#L104-L163

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin

theorem GlobalTheory.ThetaValueCont.continuousAt_frame_constant {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} (hL : L.IsLB)
    (rig : LB.Gen (L.pull (eSec G))) (sec : L.Sec) {g m : ℕ} {C : Set (Fin m → ℂ)} (hCo : IsOpen C) {b₀ : Fin m → ℂ}
    (hC₀ : b₀ ∈ C) {pt : (Fin m → ℂ) → (Sp ℂ ⟶ X)} (hy : IsHolTo C pt)
    {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} (e0 : e b₀ 0 = pt b₀ ≫ eSec G)
    (hol : IsHolTo (C ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    {p q : Fin g → (Fin m → ℂ) → (Fin g → ℂ)} (hp : ∀ k, DifferentiableOn ℂ (p k) C)
    (hq : ∀ k, DifferentiableOn ℂ (q k) C) {h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    {κ : (Fin m → ℂ) → (Fin g → ℝ) × (Fin g → ℝ)} {c : (Fin m → ℂ) → ℂ} (f₁ : (τ b₀).IsSymm)
    (f₂ : ∀ b ∈ C, ((τ b).map Complex.im).PosDef ∧
      ∀ i, h b *ᵥ p i b = Pi.single i 1 ∧ h b *ᵥ q i b = τ b *ᵥ Pi.single i 1)
    (f₃ : ∀ b ∈ C, (∀ i, (κ b).1 i = 0 ∨ (κ b).1 i = 1 / 2) ∧ ∀ i, (κ b).2 i = 0 ∨ (κ b).2 i = 1 / 2)
    (f₅ : ∀ b ∈ C, ∀ j z, ⊤ ≤ e b z ⁻¹ᵁ L.U j → ∃ ρ : (Fin g → ℂ) → ℂ, ρ z ≠ 0 ∧
      (z = 0 → ρ 0 = c b * valAt' (pt b) ((L.pull (eSec G)).U fun _ => j) (rig.s fun _ => j).val) ∧
      ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ρ w ∧
        ρ w * thetaChar (τ b) (fun i => ((κ b).1 i : ℂ)) (fun i => ((κ b).2 i : ℂ)) (h b *ᵥ w) =
          valAt' (e b w) (L.U j) (sec.f j)) : ContinuousAt c b₀ := by sorry
