-- Prove2me | Theorems.hex_ce.hex_51.Thm_GlobalTheory_CompanionTheory_SphericalDual_spherical_whittaker_long_weyl3_transpose_inv
-- name    : GlobalTheory.CompanionTheory.SphericalDual.spherical_whittaker_long_weyl3_transpose_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:40.500003+00:00
-- url     : https://prove2.me/theorems/ce51dfdf-724e-5ebc-9286-2c83b69660ae
-- title:
--   Spherical Dual: spherical whittaker long weyl3 transpose inv
-- statement:
--   The Spherical Dual construction uses the spherical whittaker long weyl3 transpose inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL3LongWeylDual.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL3LongWeylDual.lean#L15-L43

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_75.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGrowthDualWhittaker
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3LongWeylDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalDual

theorem GlobalTheory.CompanionTheory.SphericalDual.spherical_whittaker_long_weyl3_transpose_inv : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ₀ : AddChar F ℂ), (∀ x ∈ 𝒪[F], ψ₀ x = 1) → ∀ (z : Fin 3 → ℂˣ) (a b : ℤ), Spherical.sphericalWhittaker ψ₀ z (GL2LocalData.w3 * GL2LocalData.tinv (dg (unifUnit F ^ a) (unifUnit F ^ b) 1)) = if b ≤ a ∧ 0 ≤ b then (residueCard F : ℂ) ^ (-a) * Spherical.evalAt z (Spherical.schur ![0, -b, -a]) else 0 := by sorry
