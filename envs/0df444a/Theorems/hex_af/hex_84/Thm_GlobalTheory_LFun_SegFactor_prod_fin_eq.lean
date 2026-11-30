-- Prove2me | Theorems.hex_af.hex_84.Thm_GlobalTheory_LFun_SegFactor_prod_fin_eq
-- name    : GlobalTheory.LFun.SegFactor.prod_fin_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:20:06.068872+00:00
-- url     : https://prove2.me/theorems/af84aa76-e86d-561e-8792-e9c5d24b567f
-- title:
--   Seg Factor: prod fin eq
-- statement:
--   The Seg Factor construction uses the prod fin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SegmentsBoundsAndDoublingLFactor.lean#L22-L31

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

theorem GlobalTheory.LFun.SegFactor.prod_fin_eq {N k t : ℕ} (w : HeightOneSpectrum (𝓞 K)) (z : ℕ → ℂˣ) (α : Fin N → ℂˣ)
    (hα : Finset.univ.val.map α = ∑ i ∈ Finset.Icc 1 k, seg w (z i) t) (F : ℂˣ → ℂ) :
    ∏ j, F (α j) =
      ∏ i ∈ Finset.Icc 1 k, ∏ l ∈ Finset.range t, F (z i * npowU w (((t : ℂ) - 1) / 2 - l)) := by sorry
