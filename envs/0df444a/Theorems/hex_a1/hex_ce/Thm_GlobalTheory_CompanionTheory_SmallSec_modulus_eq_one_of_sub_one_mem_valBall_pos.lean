-- Prove2me | Theorems.hex_a1.hex_ce.Thm_GlobalTheory_CompanionTheory_SmallSec_modulus_eq_one_of_sub_one_mem_valBall_pos
-- name    : GlobalTheory.CompanionTheory.SmallSec.modulus_eq_one_of_sub_one_mem_valBall_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:25.119484+00:00
-- url     : https://prove2.me/theorems/a1ce9a5f-1a9a-5ae8-aebd-acb4d26c0da4
-- title:
--   Small Sec: modulus eq one of sub one mem val Ball pos
-- statement:
--   The Small Sec construction uses the modulus eq one of sub one mem val Ball pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEqOneOfSubOneMemValBallPos.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEqOneOfSubOneMemValBallPos.lean#L17-L25

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfSubOneMemValBallPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec

theorem GlobalTheory.CompanionTheory.SmallSec.modulus_eq_one_of_sub_one_mem_valBall_pos (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (hn : 1 ≤ n) (a : Fˣ)
    (ha : (a : F) - 1 ∈ valBall F (n : ℤ)) : modulus (a : F) = 1 := by sorry
