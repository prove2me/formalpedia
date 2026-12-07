-- Prove2me | Theorems.hex_b7.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_mp_inv__a57c916b8e2f
-- name    : P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_mp_inv__a57c916b8e2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:20.911889+00:00
-- url     : https://prove2.me/theorems/b7dc0a74-b87c-5d4d-bfa7-8c4260d182ad
-- title:
--   P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair mp inv  a57c916b8e2f: P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair mp inv  a57c916b8e2f
-- statement:
--   The P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair mp inv  a57c916b8e2f construction uses the P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair mp inv  a57c916b8e2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetNegIdentityGL2.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetNegIdentityGL2.lean#L25-L34

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_45.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegrandIntegrable
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTinvIff
import Definitions.hex_d1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGeneric
import Definitions.hex_07.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquation
import Definitions.hex_97.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionInvariance
import Definitions.hex_8c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverseStatement
import Definitions.hex_be.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEqStatement
import Definitions.hex_33.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegralStatement
import Definitions.hex_ee.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegralStatement
import Definitions.hex_7e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrixStatement
import Definitions.hex_09.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRightPartialFourierStatement
import Definitions.hex_1b.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBoundedStatement
import Definitions.hex_04.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntriesStatement
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourierStatement
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlockStatement
import Definitions.hex_d2.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentitiesStatement
import Definitions.hex_11.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetNegIdentityGL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair

theorem P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_mp_inv__a57c916b8e2f {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F]
    (a : Fˣ) (s : ℂ) : mp a⁻¹ s = mp a (-s) := by sorry

alias «GlobalTheory».«CompanionTheory».«GL2DualWhittakerPair».«mp_inv'» := P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_mp_inv__a57c916b8e2f
