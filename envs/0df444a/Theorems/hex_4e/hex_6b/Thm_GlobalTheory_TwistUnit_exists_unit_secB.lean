-- Prove2me | Theorems.hex_4e.hex_6b.Thm_GlobalTheory_TwistUnit_exists_unit_secB
-- name    : GlobalTheory.TwistUnit.exists_unit_secB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:05:19.527933+00:00
-- url     : https://prove2.me/theorems/4e6b4880-5bed-58d4-81de-62954b1e4917
-- title:
--   Twist Unit: exists unit sec B
-- statement:
--   The Twist Unit construction uses the exists unit sec B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralSectionUnitAt.lean#L133-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralSectionUnitAt.lean#L133-L206

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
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
open GlobalTheory
open GlobalTheory.TwistUnit
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits TopologicalSpace

theorem GlobalTheory.TwistUnit.exists_unit_secB (hLaws : Laws) (hTW : TwistBCSpanStatement) {R : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) (k : ℕ) (hk : 4 ≤ k) (χ : D.X)
    {O : Type} [CommRing O] [IsLocalRing O] (f : R →+* O) [IsLocalHom f]
    (m : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ D.P.A) :
    ∃ (σ : D.SecB k χ) (K : Type) (_ : Field K) (g : O →+* K), IsLocalHom g ∧
      ∃ (z : Spec (CommRingCat.of K)) (J : (Spec (CommRingCat.of K) ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L z J ∧
        IsUnit (sval σ (Spec.map (CommRingCat.ofHom g) ≫ m.left) z J) := by sorry
