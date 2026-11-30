-- Prove2me | Theorems.hex_c9.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FlagCst_relab_self
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.relab_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:17:36.559985+00:00
-- url     : https://prove2.me/theorems/c9be4681-6297-483e-9e7c-a2b1ec35cadc
-- title:
--   Flag Cst: relab self
-- statement:
--   The Flag Cst construction uses the relab self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountNonneg.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountNonneg.lean#L21-L22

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

theorem GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.relab_self (N : ℕ) (a : Fin N) : relab N N a = a := by sorry
