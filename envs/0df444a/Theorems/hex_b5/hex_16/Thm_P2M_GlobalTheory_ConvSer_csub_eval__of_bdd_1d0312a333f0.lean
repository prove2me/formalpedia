-- Prove2me | Theorems.hex_b5.hex_16.Thm_P2M_GlobalTheory_ConvSer_csub_eval__of_bdd_1d0312a333f0
-- name    : P2M_GlobalTheory_ConvSer_csub_eval__of_bdd_1d0312a333f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:27:37.468255+00:00
-- url     : https://prove2.me/theorems/b5165b65-853f-5ec4-b7f3-eca38dc02332
-- title:
--   P2 M Global Theory Conv Ser csub eval  of bdd 1d0312a333f0: P2 M Global Theory Conv Ser csub eval  of bdd 1d0312a333f0
-- statement:
--   The P2 M Global Theory Conv Ser csub eval  of bdd 1d0312a333f0 construction uses the P2 M Global Theory Conv Ser csub eval  of bdd 1d0312a333f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstIsRingHomOnBounded.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstIsRingHomOnBounded.lean#L113-L125

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBoundsStatement
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_ee.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstIsRingHomOnBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {σ τ : Type}
  [Fintype σ] {s : σ → MvPowerSeries τ K}

theorem P2M_GlobalTheory_ConvSer_csub_eval__of_bdd_1d0312a333f0 (hs : ∀ i, Small (s i)) {k ι : Type} [CommRing k] (φ : k →+* K)
    (a : ι → MvPowerSeries σ K) (A : MvPolynomial ι k) (ha : ∀ j, Bdd (a j)) :
    csub s (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A) =
      MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries τ K).comp φ)
        (fun j => csub s (a j)) A := by sorry

alias «GlobalTheory».«ConvSer».«csub_eval₂_of_bdd» := P2M_GlobalTheory_ConvSer_csub_eval__of_bdd_1d0312a333f0
