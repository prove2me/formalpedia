-- Prove2me | Theorems.hex_cc.hex_29.Thm_GlobalTheory_HSAmp_star_mulVec_single_dot
-- name    : GlobalTheory.HSAmp.star_mulVec_single_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:49:23.247036+00:00
-- url     : https://prove2.me/theorems/cc29e926-0fb9-5042-8548-9d38cb75da5a
-- title:
--   HSAmp: star mul Vec single dot
-- statement:
--   The HSAmp construction uses the star mul Vec single dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReLePowMulDetRe.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReLePowMulDetRe.lean#L8-L12

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_aa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimultaneousDiagonalisationPosDefHermitianStatement
import Definitions.hex_b8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReLePowMulDetRe
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.star_mulVec_single_dot (ι : Type) [Fintype ι] [DecidableEq ι]
    (T M : Matrix ι ι ℂ) (i : ι) :
    star (T *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ (T *ᵥ Pi.single i 1) = (Tᴴ * M * T) i i := by sorry
