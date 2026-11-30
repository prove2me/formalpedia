-- Prove2me | Theorems.hex_aa.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Top_ppc_lower_of_setting
-- name    : GlobalTheory.CompanionTheory.Ar.Top.ppc_lower_of_setting
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:50:13.85057+00:00
-- url     : https://prove2.me/theorems/aa03471b-179e-5c1d-ba88-3775637d0223
-- title:
--   Top: ppc lower of setting
-- statement:
--   The Top construction uses the ppc lower of setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SlopeLowerBaseSettings.lean#L76-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SlopeLowerBaseSettings.lean#L76-L108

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

theorem GlobalTheory.CompanionTheory.Ar.Top.ppc_lower_of_setting (hZ : ZhangLowerX.Statement) {II : IntersectionSystem} (hII : IsIntersectionSystem II)
    {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} [Nonempty Ψ] (T : RootTower Ψ N) {Ch Cu rd Lval : ℝ}
    (hvol : ∀ c, 0 < T.vol c) (hN : 3 * (N - T.j) + 1 ≤ N) {B : ℕ} (hB : 4 * Fintype.card Ψ * N ^ 2 ≤ B)
    {c : T.Comp} (h : T.HasBaseDegreeSettingStrict II Ch Cu rd Lval B c) :
    -((Ch + Cu / 2) * Fintype.card Ψ * (min T.j (N - T.j) : ℕ) * bigLam B rd Lval) *
        (((dimX Ψ N T.j : ℝ) + 1) * (T.vol c * testDeg Ψ N T.j)) ≤ T.PPc II B c (testPoly T.j) := by sorry
