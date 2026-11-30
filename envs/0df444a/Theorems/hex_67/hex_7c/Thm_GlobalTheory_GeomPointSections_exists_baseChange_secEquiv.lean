-- Prove2me | Theorems.hex_67.hex_7c.Thm_GlobalTheory_GeomPointSections_exists_baseChange_secEquiv
-- name    : GlobalTheory.GeomPointSections.exists_baseChange_secEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:09:22.24626+00:00
-- url     : https://prove2.me/theorems/677cd866-7e7a-4df3-a2a6-4b82f3152db8
-- title:
--   Geom Point Sections: exists base Change sec Equiv
-- statement:
--   The Geom Point Sections construction uses the exists base Change sec Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L372-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L372-L390

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections

theorem GlobalTheory.GeomPointSections.exists_baseChange_secEquiv (hBC : PolBaseChangeSt) {S S' : Scheme.{0}} (P : PolAV S) (f : S' ⟶ S) :
    ∃ P' : PolAV S', P'.g = P.g ∧ ∀ n : ℤ,
      ∃ (E : SecM P'.A P'.L n (baseOver S') ≃+ SecM P.A P.L n (Over.mk f))
        (σ : Γ((baseOver S').left, ⊤) → Γ((Over.mk f).left, ⊤)), Function.Bijective σ ∧
        (∀ c x, E (c • x) = σ c • E x) ∧
        ∀ θ' : ThetaGrp P'.A P'.L n (baseOver S'), ∃ θ : ThetaGrp P.A P.L n (Over.mk f),
          ∀ s₁' s₂' : LB.Sec (LPow P'.A P'.L n (baseOver S')), IsActOf P'.A P'.L n θ' s₁' s₂' →
            IsActOf P.A P.L n θ (SecM.toSec P.A (E (SecM.ofSec P'.A s₁'))) (SecM.toSec P.A (E (SecM.ofSec P'.A s₂'))) := by sorry
