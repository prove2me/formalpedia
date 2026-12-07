-- Prove2me | Theorems.hex_a7.hex_0a.Thm_GlobalTheory_T_norm_real_central_character_eq_one
-- name    : GlobalTheory.T.norm_real_central_character_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:11.364651+00:00
-- url     : https://prove2.me/theorems/a70af805-e225-5ff9-a28a-34744a3af4e4
-- title:
--   T: norm real central character eq one
-- statement:
--   The T construction uses the norm real central character eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealCentralCharacterEqOneStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealCentralCharacterEqOneStatement.lean#L14-L15

import Mathlib
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOne
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_51.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealCentralCharacterEqOneStatement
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
open GlobalTheory.CompanionTheory.CenTheta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_real_central_character_eq_one : ∀ (n : ℤ) (t : ℝ) (a : ℝˣ), ‖omR n t a‖ = 1 := by sorry
