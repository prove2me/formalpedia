-- Prove2me | Theorems.hex_52.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FlagCst_sepCount_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.sepCount_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:17:36.908255+00:00
-- url     : https://prove2.me/theorems/52dda8ab-8c43-428b-970f-4d02b600458d
-- title:
--   Flag Cst: sep Count nonneg
-- statement:
--   The Flag Cst construction uses the sep Count nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountNonneg.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountNonneg.lean#L24-L26

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_d1.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst
open GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.sepCount_nonneg {Ψ : Type} [Fintype Ψ] {e : ℕ} (N j : ℕ) (w : Fin e → Ψ × Fin N) :
    0 ≤ sepCount N j w := by sorry
