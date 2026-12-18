-- Prove2me | Theorems.hex_55.hex_81.Thm_GlobalTheory_UPoinc_ClassCore_exists_min
-- name    : GlobalTheory.UPoinc.ClassCore.exists_min
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:07:46.684996+00:00
-- url     : https://prove2.me/theorems/5581e72d-0d47-5d0b-8790-2e5aa5f703f5
-- title:
--   Class Core: exists min
-- statement:
--   The Class Core construction uses the exists min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassSumsDeeperLevelIntegralClosure.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassSumsDeeperLevelIntegralClosure.lean#L31-L47

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCoreStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_31.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelIntegralClosure
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_87.hex_4a.Thm_GlobalTheory_PolFan_IsFine_exists_min
import Theorems.hex_62.hex_cd.Thm_GlobalTheory_PolFan_Mark_Exist_exists_min
import Theorems.hex_86.hex_9d.Thm_GlobalTheory_SS_Slope_exists_min
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_SS_WeakNeronEx_exists_min
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_ZH_Weights_exists_min

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClassCore

theorem GlobalTheory.UPoinc.ClassCore.exists_min {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X) (hpos : ∀ x, x ≠ 0 → 0 < β x x)
    (N : ℕ) (μ : Fin 1 → X) : ∃ μ' : Fin 1 → X, (∀ u, CongMod N (μ' u) (μ u)) ∧
      ∀ μ'' : Fin 1 → X, (∀ u, CongMod N (μ'' u) (μ u)) → qW !![(1 : ℤ)] β μ' ≤ qW !![(1 : ℤ)] β μ'' := by sorry
