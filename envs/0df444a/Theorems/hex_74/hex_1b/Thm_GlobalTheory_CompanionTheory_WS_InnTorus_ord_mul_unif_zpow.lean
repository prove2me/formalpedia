-- Prove2me | Theorems.hex_74.hex_1b.Thm_GlobalTheory_CompanionTheory_WS_InnTorus_ord_mul_unif_zpow
-- name    : GlobalTheory.CompanionTheory.WS.InnTorus.ord_mul_unif_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:00.23156+00:00
-- url     : https://prove2.me/theorems/741b8c11-0ad4-5295-a633-7601c83f7ee4
-- title:
--   Inn Torus: ord mul unif zpow
-- statement:
--   The Inn Torus construction uses the ord mul unif zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L30-L37

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
open GlobalTheory.CompanionTheory.WS.InnTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.InnTorus.ord_mul_unif_zpow {x : F} (hx : x ≠ 0) (k : ℤ) :
    ord (x * (GLnLocal.uniformizer F : F) ^ k) = ord x + k := by sorry
