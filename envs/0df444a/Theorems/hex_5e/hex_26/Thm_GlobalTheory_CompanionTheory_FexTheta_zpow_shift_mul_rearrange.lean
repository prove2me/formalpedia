-- Prove2me | Theorems.hex_5e.hex_26.Thm_GlobalTheory_CompanionTheory_FexTheta_zpow_shift_mul_rearrange
-- name    : GlobalTheory.CompanionTheory.FexTheta.zpow_shift_mul_rearrange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:00:19.243455+00:00
-- url     : https://prove2.me/theorems/5e264740-6d11-560e-9b17-63fb4b8530bb
-- title:
--   Fex Theta: zpow shift mul rearrange
-- statement:
--   The Fex Theta construction uses the zpow shift mul rearrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L39-L44

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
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
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta

theorem GlobalTheory.CompanionTheory.FexTheta.zpow_shift_mul_rearrange {G : Type*} [CommGroup G] (p k u : G) (a b : ℤ) :
    p ^ (a + b) * (k * p ^ (-b) * u) = p ^ a * u * k := by sorry
