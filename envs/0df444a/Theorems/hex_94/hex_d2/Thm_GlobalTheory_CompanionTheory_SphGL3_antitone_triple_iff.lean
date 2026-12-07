-- Prove2me | Theorems.hex_94.hex_d2.Thm_GlobalTheory_CompanionTheory_SphGL3_antitone_triple_iff
-- name    : GlobalTheory.CompanionTheory.SphGL3.antitone_triple_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:58.898484+00:00
-- url     : https://prove2.me/theorems/94d27153-a0b4-50a3-96da-98f8a20d04c2
-- title:
--   Sph GL3: antitone triple iff
-- statement:
--   The Sph GL3 construction uses the antitone triple iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL3Diag.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL3Diag.lean#L14-L20

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_e2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3Diag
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphGL3

theorem GlobalTheory.CompanionTheory.SphGL3.antitone_triple_iff (a b : ℤ) : Antitone (![a, b, 0] : Fin 3 → ℤ) ↔ b ≤ a ∧ 0 ≤ b := by sorry
