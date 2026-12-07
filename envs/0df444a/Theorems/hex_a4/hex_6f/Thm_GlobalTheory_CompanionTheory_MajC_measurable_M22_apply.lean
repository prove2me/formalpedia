-- Prove2me | Theorems.hex_a4.hex_6f.Thm_GlobalTheory_CompanionTheory_MajC_measurable_M22_apply
-- name    : GlobalTheory.CompanionTheory.MajC.measurable_M22_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:31.369828+00:00
-- url     : https://prove2.me/theorems/a46ffa6d-3eeb-501d-ac52-eaa4d83a60ea
-- title:
--   Maj C: measurable M22 apply
-- statement:
--   The Maj C construction uses the measurable M22 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L9-L10

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.measurable_M22_apply (i j : Fin 2) : Measurable (fun h : M22 => h i j) := by sorry
