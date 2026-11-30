-- Prove2me | Theorems.hex_c9.hex_5c.Thm_GlobalTheory_HalfTranslate_exists_transport
-- name    : GlobalTheory.HalfTranslate.exists_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:56:41.68563+00:00
-- url     : https://prove2.me/theorems/c95cc663-e1d7-5dc5-aa28-5704bee3447e
-- title:
--   Half Translate: exists transport
-- statement:
--   The Half Translate construction uses the exists transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaNormalFormTranslateHalfPeriod.lean#L267-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaNormalFormTranslateHalfPeriod.lean#L267-L316

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
open FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)

theorem GlobalTheory.HalfTranslate.exists_transport {A' : Over (Sp ℂ)} [GrpObj A'] {L' : LB A'.left} (hL : L.IsLB) (hL' : L'.IsLB) (φ : A' ≅ A)
    [IsMonHom φ.hom] (z₀ : Fin g → ℂ) {F : A'.left ⟶ A.left}
    (hF : ∀ z, (u.ex z ≫ φ.inv).left ≫ F = (u.ex (z + z₀)).left) {w : LB.Iso L' (L.pull F)} (hw : w.IsGen)
    {e : (Fin g → ℂ) → ℂ} (he : Differentiable ℂ e) (he0 : ∀ z, e z ≠ 0) :
    ∃ u' : HolUnif A' L' g, (∀ z, u'.ex z = u.ex z ≫ φ.inv) ∧ u'.Λ = u.Λ ∧
      ∀ j k z, ⊤ ≤ (u.ex (z + z₀)).left ⁻¹ᵁ L.U j → ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L'.U k →
        u'.fr k z * isoVal w (u'.ex z).left j k = e z * u.fr j (z + z₀) := by sorry
