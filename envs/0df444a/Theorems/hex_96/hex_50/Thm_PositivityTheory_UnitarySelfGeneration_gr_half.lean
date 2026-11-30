-- Prove2me | Theorems.hex_96.hex_50.Thm_PositivityTheory_UnitarySelfGeneration_gr_half
-- name    : PositivityTheory.UnitarySelfGeneration.gr_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:02.986899+00:00
-- url     : https://prove2.me/theorems/9650210d-5103-59fd-aa3c-84450467ff2e
-- title:
--   Unitary Self Generation: gr half
-- statement:
--   The Unitary Self Generation construction uses the gr half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GramMatrixTwistedLieModels.lean#L59-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GramMatrixTwistedLieModels.lean#L59-L83

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.gr_half {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} (z : Sp ℂ ⟶ X)
    {G G' : Over X} [GrpObj G] [GrpObj G'] {Gp : Over (Spec (X.presheaf.stalk (centre z)))} [iG : GrpObj Gp]
    {φ : Gp.left ⟶ G.left} {φ' : Gp.left ⟶ G'.left} (h : IsGrpPullback Gp G (X.fromSpecStalk _) φ)
    (h' : IsGrpPullback Gp G' (X.fromSpecStalk _) φ') {L : LB G.left} {L' : LB G'.left}
    {V : Type} [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V) (M' : LieModel G' ξ V)
    (tie : ∀ e, ∃ v : Sp (DualNumber Ω) ⟶ Gp.left, v ≫ φ = (M.pt e).left ∧ v ≫ φ' = (M'.pt e).left)
    (ip : ∀ (v₀ w₀ : epsAt (R := ℂ) (Spec.map (Scheme.stalkClosedPointTo z)) ⟶ Gp) (v w : epsAt z ⟶ G)
      (v' w' : epsAt z ⟶ G') (c : ℂ), v₀.left ≫ φ = v.left → w₀.left ≫ φ = w.left → v₀.left ≫ φ' = v'.left →
      w₀.left ≫ φ' = w'.left → HodgeIP G L z v w c → HodgeIP G' L' z v' w' c)
    {r : ℕ} (b : Fin r → V) (Γ : Matrix (Fin r) (Fin r) ℂ) (hG : M.GramAt L z b Γ) : M'.GramAt L' z b Γ := by sorry
