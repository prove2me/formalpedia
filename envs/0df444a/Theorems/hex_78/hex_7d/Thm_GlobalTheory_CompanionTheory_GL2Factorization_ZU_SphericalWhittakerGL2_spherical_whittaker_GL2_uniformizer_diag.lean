-- Prove2me | Theorems.hex_78.hex_7d.Thm_GlobalTheory_CompanionTheory_GL2Factorization_ZU_SphericalWhittakerGL2_spherical_whittaker_GL2_uniformizer_diag
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2.spherical_whittaker_GL2_uniformizer_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:40.771499+00:00
-- url     : https://prove2.me/theorems/787d804b-5134-58f3-8aa5-c52d8f83835c
-- title:
--   Spherical Whittaker GL2: spherical whittaker GL2 uniformizer diag
-- statement:
--   The Spherical Whittaker GL2 construction uses the spherical whittaker GL2 uniformizer diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2Diag.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2Diag.lean#L28-L44

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2Diag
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.ZU GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2

theorem GlobalTheory.CompanionTheory.GL2Factorization.ZU.SphericalWhittakerGL2.spherical_whittaker_GL2_uniformizer_diag : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ₀ : AddChar F ℂ), (∀ x ∈ 𝒪[F], ψ₀ x = 1) → ∀ (y : Fin 2 → ℂˣ) (a b : ℤ), Spherical.sphericalWhittaker ψ₀ y (d2 (unifUnit F ^ a) (unifUnit F ^ b)) = if b ≤ a then Spherical.sqrtQ F ^ (-(a - b)) * Spherical.evalAt y (Spherical.schur ![a, b]) else 0 := by sorry
