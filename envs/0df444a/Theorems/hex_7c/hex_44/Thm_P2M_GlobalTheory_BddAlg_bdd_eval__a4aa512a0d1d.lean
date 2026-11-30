-- Prove2me | Theorems.hex_7c.hex_44.Thm_P2M_GlobalTheory_BddAlg_bdd_eval__a4aa512a0d1d
-- name    : P2M_GlobalTheory_BddAlg_bdd_eval__a4aa512a0d1d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:54:53.681171+00:00
-- url     : https://prove2.me/theorems/7c444634-e68a-4e5c-ba6c-32c343ff38ed
-- title:
--   P2 M Global Theory Bdd Alg bdd eval  a4aa512a0d1d: P2 M Global Theory Bdd Alg bdd eval  a4aa512a0d1d
-- statement:
--   The P2 M Global Theory Bdd Alg bdd eval  a4aa512a0d1d construction uses the P2 M Global Theory Bdd Alg bdd eval  a4aa512a0d1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L132-L138

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}

theorem P2M_GlobalTheory_BddAlg_bdd_eval__a4aa512a0d1d {k ι : Type} [CommRing k] (φ : k →+* K) (a : ι → MvPowerSeries σ K)
    (A : MvPolynomial ι k) (ha : ∀ j, Bdd (a j)) :
    Bdd (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A) := by sorry

alias «GlobalTheory».«BddAlg».«bdd_eval₂» := P2M_GlobalTheory_BddAlg_bdd_eval__a4aa512a0d1d
