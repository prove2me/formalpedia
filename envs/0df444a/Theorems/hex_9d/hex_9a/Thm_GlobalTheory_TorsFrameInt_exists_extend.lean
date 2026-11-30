-- Prove2me | Theorems.hex_9d.hex_9a.Thm_GlobalTheory_TorsFrameInt_exists_extend
-- name    : GlobalTheory.TorsFrameInt.exists_extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:02:50.744129+00:00
-- url     : https://prove2.me/theorems/9d9a3a90-1944-5b9a-821f-950f202603fb
-- title:
--   Tors Frame Int: exists extend
-- statement:
--   The Tors Frame Int construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L159-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L159-L190

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {X H : Scheme.{0}} {M : LB H}
  {K : Type} [Fintype K]

theorem GlobalTheory.TorsFrameInt.exists_extend (hM : M.IsLB) (p : H ⟶ Sp V) (e : Sp V ⟶ H) (hs : Smooth p) (hg : GeometricallyIntegral p)
    (he : e ≫ p = 𝟙 _) (eK : Sp (FractionRing V) ⟶ pullback p (jK V)) (h₁ : eK ≫ pullback.fst p (jK V) = jK V ≫ e)
    (h₂ : eK ≫ pullback.snd p (jK V) = 𝟙 _) (φ : K → (H ⟶ H)) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb M (fun k => pullback.fst p (jK V) ≫ φ k) ε)) (ha : a.IsGen)
    (ρ : LB.Gen (LB.LinComb M (fun k => e ≫ φ k) ε)) (hρ : ρ.IsGen) {J} (hJ : Good M (cpt (FractionRing V)) J) :
    ∃ c : LB.Gen (LB.LinComb M φ ε), ∀ x : Sp (FractionRing V) ⟶ pullback p (jK V),
      x ≫ pullback.snd p (jK V) = 𝟙 _ →
      val c (x ≫ pullback.fst p (jK V)) (cpt _) J * val a eK (cpt _) J = val a x (cpt _) J * val ρ (jK V) (cpt _) J := by sorry
