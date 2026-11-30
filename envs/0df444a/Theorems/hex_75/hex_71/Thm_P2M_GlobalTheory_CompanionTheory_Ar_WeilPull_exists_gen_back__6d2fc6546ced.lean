-- Prove2me | Theorems.hex_75.hex_71.Thm_P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:08.00901+00:00
-- url     : https://prove2.me/theorems/7571dc74-d3a6-5f95-9cfb-3c5f26cb187c
-- title:
--   P2 M Global Theory Companion Theory Ar Weil Pull exists gen back  6d2fc6546ced: P2 M Global Theory Companion Theory Ar Weil Pull exists gen back  6d2fc6546ced
-- statement:
--   The P2 M Global Theory Companion Theory Ar Weil Pull exists gen back  6d2fc6546ced construction uses the P2 M Global Theory Companion Theory Ar Weil Pull exists gen back  6d2fc6546ced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeilPairingPullbackIff.lean#L35-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeilPairingPullbackIff.lean#L35-L104

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ca.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}

theorem P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (hw : PGen w)
    {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (φ' : K → (Y ⟶ X')) (ε : K → ℤ)
    (hc : ∀ k, φ' k ≫ F = φ k) (a : LB.Gen (LB.LinComb L' φ' ε)) (ha : a.IsGen) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧ PMaps w φ' φ ε a t (𝟙 Y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«WeilPull».«exists_gen_back₀» := P2M_GlobalTheory_CompanionTheory_Ar_WeilPull_exists_gen_back__6d2fc6546ced
