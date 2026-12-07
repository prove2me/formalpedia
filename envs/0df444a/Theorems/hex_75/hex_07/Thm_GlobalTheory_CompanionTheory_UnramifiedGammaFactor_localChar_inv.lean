-- Prove2me | Theorems.hex_75.hex_07.Thm_GlobalTheory_CompanionTheory_UnramifiedGammaFactor_localChar_inv
-- name    : GlobalTheory.CompanionTheory.UnramifiedGammaFactor.localChar_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:29.954914+00:00
-- url     : https://prove2.me/theorems/7507483d-87ea-516c-b63a-b58ce763ee84
-- title:
--   Unramified Gamma Factor: local Char inv
-- statement:
--   The Unramified Gamma Factor construction uses the local Char inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedSatake.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedSatake.lean#L41-L44

import Mathlib
import Definitions.hex_1c.hex_f8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_AdmInv
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_1c.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_Pack
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedGammaFactor
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.UnramifiedGammaFactor.localChar_inv (c : HeckeCharacter K) (v : PlK K) : localChar c⁻¹ v = (localChar c v)⁻¹ := by sorry
