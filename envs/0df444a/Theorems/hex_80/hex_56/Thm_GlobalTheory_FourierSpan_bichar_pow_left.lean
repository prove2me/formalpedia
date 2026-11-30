-- Prove2me | Theorems.hex_80.hex_56.Thm_GlobalTheory_FourierSpan_bichar_pow_left
-- name    : GlobalTheory.FourierSpan.bichar_pow_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:38.601266+00:00
-- url     : https://prove2.me/theorems/80569374-a356-4ada-9702-7670ae7ce4be
-- title:
--   Fourier Span: bichar pow left
-- statement:
--   The Fourier Span construction uses the bichar pow left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemSpanTranslatesOfFixedLattice.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemSpanTranslatesOfFixedLattice.lean#L18-L22

import Mathlib
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_3a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemSpanTranslatesOfFixedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FourierSpan
variable {G : Type} [AddCommGroup G]

theorem GlobalTheory.FourierSpan.bichar_pow_left {χ : G → G → ℂ} (hχ : GlobalTheory.PlaceModel.IsBichar χ) (k : ℕ) (x y : G) :
    χ (k • x) y = χ x y ^ k := by sorry
