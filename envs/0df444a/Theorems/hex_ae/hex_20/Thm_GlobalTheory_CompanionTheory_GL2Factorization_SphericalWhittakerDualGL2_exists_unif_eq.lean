-- Prove2me | Theorems.hex_ae.hex_20.Thm_GlobalTheory_CompanionTheory_GL2Factorization_SphericalWhittakerDualGL2_exists_unif_eq
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.exists_unif_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:05.168383+00:00
-- url     : https://prove2.me/theorems/ae209969-2994-5f0b-b0c5-687bdb6d1756
-- title:
--   Spherical Whittaker Dual GL2: exists unif eq
-- statement:
--   The Spherical Whittaker Dual GL2 construction uses the exists unif eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L41-L51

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

theorem GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.exists_unif_eq : ∃ e : 𝒪[F]ˣ, unifUnit F = Iwasawa.uniformizerUnit F * unitsIncl F e := by sorry
