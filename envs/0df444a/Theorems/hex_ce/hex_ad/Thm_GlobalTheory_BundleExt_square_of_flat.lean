-- Prove2me | Theorems.hex_ce.hex_ad.Thm_GlobalTheory_BundleExt_square_of_flat
-- name    : GlobalTheory.BundleExt.square_of_flat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:10:57.351874+00:00
-- url     : https://prove2.me/theorems/ceadc236-9374-5064-b6df-346cb1527e13
-- title:
--   Bundle Ext: square of flat
-- statement:
--   The Bundle Ext construction uses the square of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L261-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L261-L310

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}

theorem GlobalTheory.BundleExt.square_of_flat {S S' B B' T : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB Y} {L' : LB X} (hM : M.IsLB)
    (hM' : M'.IsLB) {β : B' ⟶ B} {p : S ⟶ B} {p' : S' ⟶ B'} {a : S ⟶ Y} {a' : S' ⟶ X} {ψ : X ⟶ Y} {t : S' ⟶ S}
    (hψ : a' ≫ ψ = t ≫ a) (u : LB.Iso M' (M.pull β)) {w : LB.Iso (L.pull a) (M.pull p)} (hw : w.IsGen)
    {w' : LB.Iso (L'.pull a') (M'.pull p')} (hw' : w'.IsGen) {wL : LB.Iso L' (L.pull ψ)} (hwL : wL.IsGen)
    (hp : p' ≫ β = t ≫ p) (g' : T ⟶ X) [Flat g'] (g : T ⟶ Y) (j₀ : L.ι) (k₀ : L'.ι) (v : Γ(T, ⊤)ˣ)
    (hk₀ : ⊤ ≤ g' ⁻¹ᵁ L'.U k₀) (hj₀ : ⊤ ≤ g ⁻¹ᵁ L.U j₀)
    (hg : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ S'), r ≫ a' = ρ ≫ g' → r ≫ t ≫ a = ρ ≫ g)
    (hv : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (z : Z), ψ (g' (ρ z)) ∈ L.U j₀ → g' (ρ z) ∈ L'.U k₀ →
      Geo.Tor.gw wL (ρ ≫ g') z j₀ k₀ = gm ρ z ⊤ v)
    (H : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ S') (z : Z) (m : M.ι) (m' : M'.ι), r ≫ a' = ρ ≫ g' →
      β (p' (r z)) ∈ M.U m → p' (r z) ∈ M'.U m' → a (t (r z)) ∈ L.U j₀ → a' (r z) ∈ L'.U k₀ →
      Geo.Tor.gw u (r ≫ p') z m m' * Geo.Tor.gw w' r z m' (fun _ => k₀) =
        Geo.Tor.gw w (r ≫ t) z m (fun _ => j₀) * gm ρ z ⊤ v)
    {Z : Scheme.{0}} (r : Z ⟶ S') (z : Z) (hz : a' (r z) ∈ Set.range g') (m : M.ι) (m' : M'.ι) (j : L.ι)
    (k : L'.ι) (hm : β (p' (r z)) ∈ M.U m) (hm' : p' (r z) ∈ M'.U m') (hj : a (t (r z)) ∈ L.U j)
    (hk : a' (r z) ∈ L'.U k) :
    Geo.Tor.gw u (r ≫ p') z m m' * Geo.Tor.gw w' r z m' (fun _ => k) =
      Geo.Tor.gw w (r ≫ t) z m (fun _ => j) * Geo.Tor.gw wL (r ≫ a') z j k := by sorry
