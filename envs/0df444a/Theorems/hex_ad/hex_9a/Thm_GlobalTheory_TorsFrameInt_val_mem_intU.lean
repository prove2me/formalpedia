-- Prove2me | Theorems.hex_ad.hex_9a.Thm_GlobalTheory_TorsFrameInt_val_mem_intU
-- name    : GlobalTheory.TorsFrameInt.val_mem_intU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:06:48.584283+00:00
-- url     : https://prove2.me/theorems/ad9a70f6-d4f0-5b5c-b327-8f881c3fd462
-- title:
--   Tors Frame Int: val mem int U
-- statement:
--   The Tors Frame Int construction uses the val mem int U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L152-L157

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
omit [IsDiscreteValuationRing V]

theorem GlobalTheory.TorsFrameInt.val_mem_intU {Y : Scheme.{0}} {φ : K → (Y ⟶ H)} {ε : K → ℤ} (c : LB.Gen (LB.LinComb M φ ε)) (g : Sp V ⟶ Y)
    (r : Sp (FractionRing V) ⟶ Y) (hr : r = jK V ≫ g) (J : (Sp (FractionRing V) ⟶ H) → M.ι)
    (h : ∀ k, ⊤ ≤ (g ≫ φ k) ⁻¹ᵁ M.U (J (r ≫ φ k))) : val c r (cpt _) J ∈ intU V := by sorry
