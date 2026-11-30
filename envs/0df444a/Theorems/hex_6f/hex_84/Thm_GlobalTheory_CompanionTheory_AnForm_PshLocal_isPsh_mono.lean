-- Prove2me | Theorems.hex_6f.hex_84.Thm_GlobalTheory_CompanionTheory_AnForm_PshLocal_isPsh_mono
-- name    : GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:07.622956+00:00
-- url     : https://prove2.me/theorems/6f84289a-15a6-54b0-b8de-b3226be2f6ea
-- title:
--   Psh Local: is Psh mono
-- statement:
--   The Psh Local construction uses the is Psh mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlurisubharmonicLocal.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlurisubharmonicLocal.lean#L9-L13

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnForm GlobalTheory.CompanionTheory.AnForm.PshLocal
open Filter Topology ReciprocityTheory.AnForm.A

theorem GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_mono {n : ℕ} {V W : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ} (hWV : W ⊆ V)
    (h : IsPsh V φ) : IsPsh W φ := by sorry
