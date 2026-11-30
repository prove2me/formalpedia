-- Prove2me | Theorems.hex_49.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_subframe_map_posSemidef
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.subframe_map_posSemidef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:18.346164+00:00
-- url     : https://prove2.me/theorems/497d4a82-b457-4343-9451-83ede750d92e
-- title:
--   Flat: subframe map pos Semidef
-- statement:
--   The Flat construction uses the subframe map pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SubframeDetLogGrowth.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SubframeDetLogGrowth.lean#L14-L35

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped ComplexOrder MatrixOrder
variable {g k : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.subframe_map_posSemidef {A : Matrix (Fin g) (Fin g) ℝ} (h : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by sorry
