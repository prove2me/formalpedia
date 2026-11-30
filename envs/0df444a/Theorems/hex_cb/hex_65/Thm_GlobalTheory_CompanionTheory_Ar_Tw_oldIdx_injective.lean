-- Prove2me | Theorems.hex_cb.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Tw_oldIdx_injective
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.oldIdx_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:55.352039+00:00
-- url     : https://prove2.me/theorems/cb65f5fb-4499-4c82-8b6c-b7f3304ba590
-- title:
--   Tw: old Idx injective
-- statement:
--   The Tw construction uses the old Idx injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L10-L15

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

theorem GlobalTheory.CompanionTheory.Ar.Tw.oldIdx_injective {K : Type} {ι : K → Type} :
    Function.Injective (oldIdx (ι := ι)) := by sorry
