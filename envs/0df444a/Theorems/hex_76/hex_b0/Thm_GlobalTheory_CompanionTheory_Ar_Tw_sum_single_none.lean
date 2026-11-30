-- Prove2me | Theorems.hex_76.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Tw_sum_single_none
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.sum_single_none
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:19:14.946532+00:00
-- url     : https://prove2.me/theorems/76b0c45f-7324-4954-8d19-bc0697e96547
-- title:
--   Tw: sum single none
-- statement:
--   The Tw construction uses the sum single none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L41-L62

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_c1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo

theorem GlobalTheory.CompanionTheory.Ar.Tw.sum_single_none {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] (j : Fin 2) (o : Option K) :
    ∑ i, (Finsupp.single (⟨none, j⟩ : Σ o, Tb ι o) 2) ⟨o, i⟩ = o.elim 2 (fun _ => 0) := by sorry
