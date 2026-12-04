-- Prove2me | Theorems.hex_63.hex_55.Thm_GlobalTheory_LevStab_exists_isometry_of_levAut
-- name    : GlobalTheory.LevStab.exists_isometry_of_levAut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:17:50.299695+00:00
-- url     : https://prove2.me/theorems/6355ba41-e588-5fc5-80d8-da475aedcf7e
-- title:
--   Lev Stab: exists isometry of lev Aut
-- statement:
--   The Lev Stab construction uses the exists isometry of lev Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LevelAutomorphismPeriodFamily.lean#L74-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LevelAutomorphismPeriodFamily.lean#L74-L123

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPeriodCompIsometry
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_e9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelAutomorphismPeriodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LevStab
open GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {ty : Fin g → (E →+* ℂ)}

theorem GlobalTheory.LevStab.exists_isometry_of_levAut (F : FamilyUnif Xo σ ty) {s : Sim D} {ρ : Xo.X ≅ Xo.X} (hρ : Xo.LevAut s ρ)
    {i j : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)} {P' : (F.Di j).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (F.Di i) ty P) (hP' : IsPeriod (F.Di j) ty P') (hu : F.u i P ≫ ρ.hom = F.u j P') :
    ∃ gam : (F.Di i).La ≃ₗ[𝓞 E] (F.Di j).La, (∀ a b, (F.Di j).EF (gam a) (gam b) = (F.Di i).EF a b) ∧
      ∀ a, gam (F.t i (s.f l.M a)) - F.t j a ∈ l.Mb • (⊤ : Submodule (𝓞 E) (F.Di j).La) := by sorry
