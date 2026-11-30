-- Prove2me | Theorems.hex_d8.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Top_eq_of_tendsto_coeffs
-- name    : GlobalTheory.CompanionTheory.Ar.Top.eq_of_tendsto_coeffs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:01:09.080998+00:00
-- url     : https://prove2.me/theorems/d81c591e-ad34-55e5-aaa0-5c0d0b643237
-- title:
--   Top: eq of tendsto coeffs
-- statement:
--   The Top construction uses the eq of tendsto coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerIdentityAtCutoff.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerIdentityAtCutoff.lean#L61-L71

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_82.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumDeltaDecompositionStatement
import Definitions.hex_b6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalPowerSumStatement
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsFlagDegreeOnePolysStatement
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Definitions.hex_11.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RemainderTermSummableStatement
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerIdentityAtCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.eq_of_tendsto_coeffs {a b R E : ℕ → ℝ} {v H L s t A b₀ r : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 b₀)) (hR : Tendsto R atTop (𝓝 r))
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ B in atTop, L = v * (H - a B * s - b B * t + R B) + E B) :
    L = v * (H - A * s - b₀ * t + r) := by sorry
