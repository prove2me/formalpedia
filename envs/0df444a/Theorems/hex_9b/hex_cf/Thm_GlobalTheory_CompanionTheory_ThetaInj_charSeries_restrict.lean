-- Prove2me | Theorems.hex_9b.hex_cf.Thm_GlobalTheory_CompanionTheory_ThetaInj_charSeries_restrict
-- name    : GlobalTheory.CompanionTheory.ThetaInj.charSeries_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:59.810822+00:00
-- url     : https://prove2.me/theorems/9bcf30ca-8b45-5e6d-868e-da370c5e1a6d
-- title:
--   Theta Inj: char Series restrict
-- statement:
--   The Theta Inj construction uses the char Series restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/HeisenbergCommutingOperatorScalar.lean#L37-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/HeisenbergCommutingOperatorScalar.lean#L37-L69

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaInj

theorem GlobalTheory.CompanionTheory.ThetaInj.charSeries_restrict {A I : Type} [AddCommGroup A] (e : I → A → ℂ) (c : I → ℂ)
    (hmul : ∀ i a b, e i (a + b) = e i a * e i b) (hle : ∀ i a, ‖e i a‖ ≤ 1)
    (hs : Summable (fun i => ‖c i‖)) (hF : ∀ a, ∑' i, c i * e i a = 0) (t : A) [∀ i, Decidable (e i t = 1)] (a : A) :
    ∑' i, (if e i t = 1 then c i else 0) * e i a = 0 := by sorry
