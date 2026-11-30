-- Prove2me | Theorems.hex_ba.hex_fa.Thm_P2M_RootFieldNumerics_TF_fib_eq__1d761388b054
-- name    : P2M_RootFieldNumerics_TF_fib_eq__1d761388b054
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:40.592323+00:00
-- url     : https://prove2.me/theorems/bafa4d04-7fd1-5ab7-ba38-6f5d08542787
-- title:
--   P2 M Root Field Numerics TF fib eq  1d761388b054: P2 M Root Field Numerics TF fib eq  1d761388b054
-- statement:
--   The P2 M Root Field Numerics TF fib eq  1d761388b054 construction uses the P2 M Root Field Numerics TF fib eq  1d761388b054 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TestPolynomialShiftValues.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TestPolynomialShiftValues.lean#L114-L124

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.TF
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open Formalism.L2.Geo.WeylPolynomialAlgebra Formalism.L2.Geo.BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem P2M_RootFieldNumerics_TF_fib_eq__1d761388b054 (j : ℕ) :
    (fibClass j : RP Ψ N) = C ((-1 : ℝ) ^ (idxS Ψ N j).card) * ∏ t ∈ idxS Ψ N j, ell t := by sorry

alias «RootFieldNumerics».«TF».«fib_eq'» := P2M_RootFieldNumerics_TF_fib_eq__1d761388b054
