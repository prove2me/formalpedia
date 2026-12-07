-- Prove2me | Theorems.hex_6b.hex_5f.Thm_GlobalTheory_CompanionTheory_ConverseGL3_diag_embed_mul_lower
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.diag_embed_mul_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:34.559086+00:00
-- url     : https://prove2.me/theorems/6b5fc751-ef39-550e-b030-afb696bcdf09
-- title:
--   Converse GL3: diag embed mul lower
-- statement:
--   The Converse GL3 construction uses the diag embed mul lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L78-L86

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2

theorem GlobalTheory.CompanionTheory.ConverseGL3.diag_embed_mul_lower (γ : GL (Fin 2) ℚ) (h11 : γ.val 1 1 = 0) {t : ℚ} (ht : t * γ.val 1 0 = γ.val 0 1)
    (c : 𝔸[ℚ]) : dia (e1 γ) * lowM c = uni (A t * c) 0 0 * dia (e1 γ) := by sorry
