-- Prove2me | Theorems.hex_60.hex_7b.Thm_GlobalTheory_CompanionTheory_IntCoord_val_int
-- name    : GlobalTheory.CompanionTheory.IntCoord.val_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:40.58721+00:00
-- url     : https://prove2.me/theorems/607b1788-038f-519c-a407-8f8a13e4261e
-- title:
--   Int Coord: val int
-- statement:
--   The Int Coord construction uses the val int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L32-L34

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
open GroundTheory.Global.AdicLiesOver
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntCoord
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.IntCoord.val_int (w : HeightOneSpectrum (𝓞 K)) (z : ℤ) : w.valuation K (z : K) =
    w.valuation K (algebraMap (𝓞 K) K (z : 𝓞 K)) := by sorry
