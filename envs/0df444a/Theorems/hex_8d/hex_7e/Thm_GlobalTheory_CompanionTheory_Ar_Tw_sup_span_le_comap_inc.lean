-- Prove2me | Theorems.hex_8d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Tw_sup_span_le_comap_inc
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.sup_span_le_comap_inc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:44.849008+00:00
-- url     : https://prove2.me/theorems/8d7e3c67-4529-49d2-9dff-8fd1600394e7
-- title:
--   Tw: sup span le comap inc
-- statement:
--   The Tw construction uses the sup span le comap inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HorizontalDivSuppTwist.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HorizontalDivSuppTwist.lean#L17-L24

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_72.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HorizontalDivSuppTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw

theorem GlobalTheory.CompanionTheory.Ar.Tw.sup_span_le_comap_inc {K : Type} {ι : K → Type} (p : ℕ) {P : Ideal (MRing ι)}
    {s : MRing ι} {Q : Ideal (MRing (Tb ι))}
    (h : twist p P ⊔ Ideal.span {(inc s : MRing (Tb ι))} ≤ Q) :
    P ⊔ Ideal.span {s} ≤ Q.comap inc := by sorry
