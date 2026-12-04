-- Prove2me | Theorems.hex_a6.hex_00.Thm_GlobalTheory_PowGerm_FrameN_core_iff
-- name    : GlobalTheory.PowGerm.FrameN.core_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:41:34.004003+00:00
-- url     : https://prove2.me/theorems/a60099c2-869c-5552-a3e5-cbd0615bee6b
-- title:
--   Frame N: core iff
-- statement:
--   The Frame N construction uses the core iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameNStHolds.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameNStHolds.lean#L114-L159

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.FrameN
open GlobalTheory.BoxFamily
variable {X X' Y Y₀ Y₁ Y₂ Z : Scheme.{0}} {M : LB X} {M' : LB X'} {n : ℕ} {pr : Fin n → (X' ⟶ X)}

theorem GlobalTheory.PowGerm.FrameN.core_iff (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) (hw : w.IsGen)
    {x : Y₀ ⟶ X} (τ₁ : LB.Gen (LB.LinComb M (K := Fin 1) (fun _ => x) (fun _ => 1))) (h₁ : τ₁.IsGen)
    (cp : Fin n → (Y₂ ⟶ Y₀)) {zv : Y₂ ⟶ X'} (hz : ∀ i, zv ≫ pr i = cp i ≫ x)
    (τ₂ : LB.Gen (LB.LinComb M' (K := Fin 1) (fun _ => zv) (fun _ => 1))) (h₂ : τ₂.IsGen)
    (hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (y : Z) (J J'), Good M y J → Good M' y J' →
      om w y J J' (r ≫ zv) * val τ₂ r y J' = ∏ i, val τ₁ (r ≫ cp i) y J)
    (s : Y ⟶ Y₂) (g : Y₁ ⟶ X') (z : Y ⟶ Y₁) (hzg : z ≫ g = s ≫ zv) (q : ℕ)
    {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ} (c : LB.Gen (LB.LinComb M φ ε))
    (hc : ∀ y J, Good M y J → val c (𝟙 Y) y J = ∏ i, val τ₁ (s ≫ cp i) y J ^ q)
    (σ : LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => g) (fun _ => (q : ℤ)))) (a : Γ(Y, ⊤)) :
    (∃ (τ : LB.Gen (LB.LinComb M' (K := PUnit.{1}) (fun _ => z ≫ g) (fun _ => (q : ℤ))))
      (b : LB.Gen (LB.LinComb M (K := Fin n) (fun i => (z ≫ g) ≫ pr i) (fun _ => (q : ℤ)))),
      GeneratorPullback.MapsAt M M' pr w (z ≫ g) q τ b ∧ LB.Gen.Corr M _ _ _ _ b c ∧
      ∀ j : Fin 1 → M'.ι, (Y.presheaf.map (homOfLE (ExpBijectiveUniformisation.wchart_comp_le M' g z j)).op).hom ((z.app _).hom (σ.f j)) =
        (Y.presheaf.map (homOfLE le_top).op).hom a * (τ.s (fun _ => j 0)).val) ↔
    ∀ y J, Good M' y J → sval σ z y J = gs (𝟙 Y) y ⊤ a * (val τ₂ s y J ^ q).val := by sorry
