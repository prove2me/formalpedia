-- Prove2me | Theorems.hex_9a.hex_0f.Thm_PositivityTheory_UnitarySelfGeneration_gr_core
-- name    : PositivityTheory.UnitarySelfGeneration.gr_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:55:46.142982+00:00
-- url     : https://prove2.me/theorems/9a0f6219-6ce6-5f23-9b37-ff70fb388b55
-- title:
--   Unitary Self Generation: gr core
-- statement:
--   The Unitary Self Generation construction uses the gr core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GramMatrixTwistedLieModels.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/GramMatrixTwistedLieModels.lean#L25-L57

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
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

theorem PositivityTheory.UnitarySelfGeneration.gr_core {X : Scheme.{0}} {Ω R : Type} [Field Ω] [CommRing R] {x : Sp R ⟶ X} (hx : Mono x)
    (z : Sp ℂ ⟶ X) (s : R →+* ℂ) (k : R →+* Ω) (hz : spMap s ≫ x = z)
    {G G' : Over X} [GrpObj G] [GrpObj G'] {Gp : Over (Sp R)} [GrpObj Gp]
    {φ : Gp.left ⟶ G.left} {φ' : Gp.left ⟶ G'.left} (h : IsGrpPullback Gp G x φ) (h' : IsGrpPullback Gp G' x φ')
    (m : Sp (DualNumber Ω) ⟶ G.left) (m' : Sp (DualNumber Ω) ⟶ G'.left) (u : Sp (DualNumber Ω) ⟶ Gp.left)
    (hu : u ≫ φ = m) (hu' : u ≫ φ' = m') (v : epsAt z ⟶ G) (a : epsAt x ⟶ G) (ha1 : IsTanAt G x a)
    (ha2 : m = spMap (dualMap k) ≫ a.left) (ha3 : v.left = spMap (dualMap s) ≫ a.left) :
    ∃ (v₀ : epsAt (spMap s) ⟶ Gp) (v' : epsAt z ⟶ G') (a' : epsAt x ⟶ G'),
      v₀.left ≫ φ = v.left ∧ v₀.left ≫ φ' = v'.left ∧ IsTanAt G' x a' ∧ m' = spMap (dualMap k) ≫ a'.left ∧
        v'.left = spMap (dualMap s) ≫ a'.left := by sorry
