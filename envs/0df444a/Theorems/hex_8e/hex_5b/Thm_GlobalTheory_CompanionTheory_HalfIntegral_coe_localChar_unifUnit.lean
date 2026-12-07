-- Prove2me | Theorems.hex_8e.hex_5b.Thm_GlobalTheory_CompanionTheory_HalfIntegral_coe_localChar_unifUnit
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.coe_localChar_unifUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:49.099336+00:00
-- url     : https://prove2.me/theorems/8e5bfbd1-bd03-5440-9975-f3f7e484e3c0
-- title:
--   Half Integral: coe local Char unif Unit
-- statement:
--   The Half Integral construction uses the coe local Char unif Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdUniformizerEqOne.lean#L39-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdUniformizerEqOne.lean#L39-L75

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open Ad3 Ad3.S
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)
open GroundTheory.Global.RationalSymbol (prime)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral

theorem GlobalTheory.CompanionTheory.HalfIntegral.coe_localChar_unifUnit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (v : Pl)
    (hv : ¬ prime v ∣ N) :
    χ (prime v : ZMod N) = (localChar (DirichletHecke.heckeCharacter χ) v (unifUnit (Qv v)) : ℂ) := by sorry
