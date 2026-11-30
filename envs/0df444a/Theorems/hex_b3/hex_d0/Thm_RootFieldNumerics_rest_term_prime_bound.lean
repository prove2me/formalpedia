-- Prove2me | Theorems.hex_b3.hex_d0.Thm_RootFieldNumerics_rest_term_prime_bound
-- name    : RootFieldNumerics.rest_term_prime_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:11:23.153829+00:00
-- url     : https://prove2.me/theorems/b3d0ff9f-3801-5bca-bfdd-881cb6bf11bd
-- title:
--   Root Field Numerics: rest term prime bound
-- statement:
--   The Root Field Numerics construction uses the rest term prime bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TwoMulThreePowLeFactorial.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TwoMulThreePowLeFactorial.lean#L51-L64

import Definitions.hex_77.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PrimeWeightEqZeroOfLt
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PRestInnerTsumBound
import Definitions.hex_af.hex_04.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LieTermFlagBoundStatement
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormulaStatement
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_83.hex_86.Def_Development_WeilBound_CoreStatements_FlagImmersions_TwoMulThreePowLeFactorial
import Theorems.hex_65.hex_15.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_primeWeight_nonneg_6255b916e79a
import Theorems.hex_7c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_prime_partial_le_66a4bd05bbf2
import Theorems.hex_6e.hex_13.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestInnerTsumBound_proof_ac904daf09ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open GroundTheory.Heights₂.Heights.RestTerms (RestInnerTsumBound.proof)
open GroundTheory.Heights₂.Heights.RestTerms.Elem (primeWeight primeWeight_nonneg prime_partial_le)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem RootFieldNumerics.rest_term_prime_bound (j p : ℕ) (fr : ℕ → Ψ ⊕ Ψ) (k : ℕ) (Q : RP Ψ N) (M : ℝ) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hM : ∀ σ, |k * degFl (pLie j (k - 1) σ * Q)| ≤ M) :
    |restTerm j p fr k Q| ≤ Real.log p * (M * (2 * ((p : ℝ) ^ k)⁻¹)) := by sorry
