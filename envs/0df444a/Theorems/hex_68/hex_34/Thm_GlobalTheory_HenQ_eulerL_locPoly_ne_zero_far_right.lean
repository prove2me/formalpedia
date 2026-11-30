-- Prove2me | Theorems.hex_68.hex_34.Thm_GlobalTheory_HenQ_eulerL_locPoly_ne_zero_far_right
-- name    : GlobalTheory.HenQ.eulerL_locPoly_ne_zero_far_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:21.632724+00:00
-- url     : https://prove2.me/theorems/6834ddf4-4dfc-5818-afaa-fe5f98a3dff9
-- title:
--   Hen Q: euler L loc Poly ne zero far right
-- statement:
--   The Hen Q construction uses the euler L loc Poly ne zero far right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L58-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L58-L128

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
open GlobalTheory GlobalTheory.HenQ

theorem GlobalTheory.HenQ.eulerL_locPoly_ne_zero_far_right : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Set (HeightOneSpectrum (𝓞 K))) (B : HeightOneSpectrum (𝓞 K) → Multiset ℂˣ) (c : ℝ),
    (∀ w ∉ S, (B w).card = n) → (∀ w ∉ S, ∀ b ∈ B w, ‖(b : ℂ)‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ c) →
    ∀ s : ℂ, c + 2 < s.re → eulerL K (fun w => (B w).map fun b => (b : ℂ)) S s ≠ 0 ∧
      ∀ w ∉ S, (locPoly (B w)).eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ≠ 0 := by sorry
