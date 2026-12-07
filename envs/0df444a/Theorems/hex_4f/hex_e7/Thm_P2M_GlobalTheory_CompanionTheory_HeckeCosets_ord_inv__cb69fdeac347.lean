-- Prove2me | Theorems.hex_4f.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347
-- name    : P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:28.192812+00:00
-- url     : https://prove2.me/theorems/4fe7a925-7086-5270-98cc-30315d705aab
-- title:
--   P2 M Global Theory Companion Theory Hecke Cosets ord inv  cb69fdeac347: P2 M Global Theory Companion Theory Hecke Cosets ord inv  cb69fdeac347
-- statement:
--   The P2 M Global Theory Companion Theory Hecke Cosets ord inv  cb69fdeac347 construction uses the P2 M Global Theory Companion Theory Hecke Cosets ord inv  cb69fdeac347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L24-L27

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347 {x : F} (hx : x ≠ 0) : ord x⁻¹ = - ord x := by sorry

alias «GlobalTheory».«CompanionTheory».«HeckeCosets».«ord_inv'» := P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347
