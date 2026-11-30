-- Prove2me | Theorems.hex_76.hex_ee.Thm_GlobalTheory_SmallJets_small_characters_span_jets
-- name    : GlobalTheory.SmallJets.small_characters_span_jets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:47:00.649855+00:00
-- url     : https://prove2.me/theorems/76ee9a42-9692-412f-8d29-ba68e17198fd
-- title:
--   Small Jets: small characters span jets
-- statement:
--   The Small Jets construction uses the small characters span jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallCharactersSpanJets.lean#L425-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallCharactersSpanJets.lean#L425-L505

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
open Chart ChartBaseChange

theorem GlobalTheory.SmallJets.small_characters_span_jets : Laws → TwistBCSpanStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q → ∀ (r : ℕ) (b : Module.Basis (Fin r) ℤ D.toPre.X) (Cc M₀ : ℝ), 0 ≤ Cc → 0 ≤ M₀ → (∀ j, (Q (b j) : ℝ) ≤ Cc) → (∀ j z, |(QForm.bOf D.toPre Q (b j) z : ℝ)| ≤ M₀ * Q z) → ∀ q n : ℕ, 4 * n + 4 ≤ q → (n : ℝ) * M₀ < q → ∀ (d : ℕ) (x : ∀ m : ℕ, Chart.sp (R₀ := V) (Chart.JetR V (Fin d) m) ⟶ G), Chart.IsUnivChart G d x → ∀ τ : LB.Gen (LB.LinComb U.LG.L (K := Fin 1) (fun _ => (x n).left ≫ 𝟙 G.left) (fun _ => (q : ℤ))), τ.IsGen → ∃ (l : ℕ) (σ : Fin l → H0 U.LG.L q) (f : Fin l → ∀ α, D.toPre.SecB q α) (χ : Fin l → D.toPre.X) (a : Fin l → Chart.JetR V (Fin d) n), (∀ i e, U.ExpandsAt e q (σ i) (f i)) ∧ (∀ i, ∃ Φ : Fam D.toPre (FractionRing V) q, (∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε q) (Φ.s α) (D.toPre.famφB α) (DegPre.famε q) (f i α) (DegPre.prB D.toPre (FractionRing V)).left 1)) ∧ (∀ i, (Q (χ i) : ℝ) ≤ (n : ℝ) ^ 2 * Cc) ∧ (∀ i α, (∀ z, α ≠ χ i + q • z) → ∀ j, (f i α).f j = 0) ∧ (∀ i, (∀ (z : (Chart.sp (R₀ := V) (Chart.JetR V (Fin d) n)).left) (J), Good U.LG.L z J → sval (σ i) (x n).left z J = gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (Chart.JetR V (Fin d) n))).inv.hom (a i)) * (val τ (𝟙 _) z J).val)) ∧ Submodule.span V (Set.range a) = ⊤ := by sorry
