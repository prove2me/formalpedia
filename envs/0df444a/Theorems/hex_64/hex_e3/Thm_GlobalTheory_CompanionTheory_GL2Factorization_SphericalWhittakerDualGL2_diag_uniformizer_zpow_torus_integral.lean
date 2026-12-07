-- Prove2me | Theorems.hex_64.hex_e3.Thm_GlobalTheory_CompanionTheory_GL2Factorization_SphericalWhittakerDualGL2_diag_uniformizer_zpow_torus_integral
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.diag_uniformizer_zpow_torus_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:22.650366+00:00
-- url     : https://prove2.me/theorems/64e3ecc5-8f69-5c80-8dc2-49346c74b4d7
-- title:
--   Spherical Whittaker Dual GL2: diag uniformizer zpow torus integral
-- statement:
--   The Spherical Whittaker Dual GL2 construction uses the diag uniformizer zpow torus integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L53-L69

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2LongWeylDual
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.diag_uniformizer_zpow_torus_integral (c d : ℤ) : ∃ k ∈ GLnLocal.integralGL F 2,
    d2 (unifUnit F ^ c) (unifUnit F ^ d) = Iwasawa.torusPow F 2 ![c, d] * k := by sorry
