-- Prove2me | Theorems.hex_58.hex_fd.Thm_GlobalTheory_LFun_SegFactor_entry_inv_mul
-- name    : GlobalTheory.LFun.SegFactor.entry_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:20:02.443916+00:00
-- url     : https://prove2.me/theorems/58fd2eb6-0f30-5b06-af72-e23ce2825d2f
-- title:
--   Seg Factor: entry inv mul
-- statement:
--   The Seg Factor construction uses the entry inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L54-L67

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SegmentsBoundsAndDoublingLFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SegFactor
open GlobalTheory.LFun
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LFun.SegFactor.entry_inv_mul (w : HeightOneSpectrum (𝓞 K)) (z : ℂˣ) {t l : ℕ} (hl : l < t) :
    (((z * npowU w (((t : ℂ) - 1) / 2 - l))⁻¹ : ℂˣ) : ℂ) *
        ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-((t : ℂ) / 2 + 1 / 2)) =
      (z : ℂ)⁻¹ * (((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (t - 1 - l + 1))⁻¹ := by sorry
