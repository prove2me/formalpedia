-- Prove2me | Theorems.hex_b7.hex_ab.Thm_GlobalTheory_ZH_ThetaSys_exists_admissible_isEulerSystem
-- name    : GlobalTheory.ZH.ThetaSys.exists_admissible_isEulerSystem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:49:21.587952+00:00
-- url     : https://prove2.me/theorems/b7ab9e04-f90c-49e8-80b5-070e939be7f4
-- title:
--   Theta Sys: exists admissible is Euler System
-- statement:
--   The Theta Sys construction uses the exists admissible is Euler System property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L578-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L578-L587

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {o Ω}

theorem GlobalTheory.ZH.ThetaSys.exists_admissible_isEulerSystem (S : ThetaSys o Ω) (h : S.R = ⊥) (hth : ∀ x, S.th x = 1) (hev : ∀ x i, S.ev x i = 1) :
    ∃ (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.admitted M U₀ ∧ S.IsEE M U₀ EE ∧
      ∀ (p : ℕ) [Fact p.Prime], (∃ φ : o →+* PadicAlgCl p, (∀ a, ‖φ a‖ ≤ 1) ∧ Function.Injective φ) →
        ∃ (z : M.Z) (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p),
          M.Cen U₀ z y ∧ S.At M y y₀ ∧ (∀ a, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) ∧ Nonempty (S.Test p y₀) := by sorry
