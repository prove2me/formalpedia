-- Prove2me | Theorems.hex_d7.hex_93.Thm_GlobalTheory_LFun_dSfun_ne_zero_of_re_pos
-- name    : GlobalTheory.LFun.dSfun_ne_zero_of_re_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:26:55.78949+00:00
-- url     : https://prove2.me/theorems/d79357bc-2cbc-5531-a20c-f67f845df103
-- title:
--   LFun: d Sfun ne zero of re pos
-- statement:
--   The LFun construction uses the d Sfun ne zero of re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PartialNormalizingFactorProductAnalyticNeZero.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PartialNormalizingFactorProductAnalyticNeZero.lean#L25-L28

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_ca.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialNormalizingFactorProductAnalyticNeZero
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LFun.dSfun_ne_zero_of_re_pos (S : Set (HeightOneSpectrum (𝓞 F))) (a b : ℕ) {s : ℂ} (hs : 0 < s.re) :
    dSfun E S a b s ≠ 0 := by sorry
