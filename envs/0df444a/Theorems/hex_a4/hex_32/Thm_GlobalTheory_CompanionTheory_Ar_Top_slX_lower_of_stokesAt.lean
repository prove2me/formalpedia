-- Prove2me | Theorems.hex_a4.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Top_slX_lower_of_stokesAt
-- name    : GlobalTheory.CompanionTheory.Ar.Top.slX_lower_of_stokesAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:50:14.171763+00:00
-- url     : https://prove2.me/theorems/a432ebbc-bc45-5079-abbf-c810bc8fdc9e
-- title:
--   Top: sl X lower of stokes At
-- statement:
--   The Top construction uses the sl X lower of stokes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SlopeLowerBaseSettings.lean#L16-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SlopeLowerBaseSettings.lean#L16-L74

import Mathlib
import Definitions.hex_f7.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBaseDegreeSettingStrict
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_f5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SlopeLowerBaseSettings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.slX_lower_of_stokesAt (hZ : ZhangLowerX.Statement) {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
    [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E}
    {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt] (X : ComponentSetting D O Lt) (Ch Cu : ℝ)
    (hII : IsIntersectionSystem II) (hpos : CuspBundlePos X) (hconj : MUConjInvariant X)
    (hint : HtInterior Ch X) (hbd : HtBoundary Ch X) (hmean : CuspMean Cu X) (hdeg : 0 < degMu X.H)
    (hN : 3 * D.j' + 1 ≤ D.N) (B : ℕ) (hB1 : 4 * D.f + 2 ≤ B) (hB2 : 4 * D.f * D.N ^ 2 ≤ B)
    (hS : StokesAt X B) :
    -((Ch + Cu / 2) * D.f * D.j' * X.La B) ≤ slX X B := by sorry
