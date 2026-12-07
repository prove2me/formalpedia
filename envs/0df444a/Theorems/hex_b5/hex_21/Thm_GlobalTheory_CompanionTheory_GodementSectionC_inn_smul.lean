-- Prove2me | Theorems.hex_b5.hex_21.Thm_GlobalTheory_CompanionTheory_GodementSectionC_inn_smul
-- name    : GlobalTheory.CompanionTheory.GodementSectionC.inn_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:44.721142+00:00
-- url     : https://prove2.me/theorems/b521d8ee-9813-574e-93ea-8f6e96c75713
-- title:
--   Godement Section C: inn smul
-- statement:
--   The Godement Section C construction uses the inn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzStable.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzStable.lean#L39-L46

import Mathlib
import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementSectionC
open Ad3.K.LC

theorem GlobalTheory.CompanionTheory.GodementSectionC.inn_smul (c : ℂ) (Ψ : Sw) (g : GL (Fin 3) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    inn (c • Ψ) g M t = c * inn Ψ g M t := by sorry
