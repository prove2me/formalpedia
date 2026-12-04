-- Prove2me | Theorems.hex_8e.hex_5f.Thm_GlobalTheory_ThetaPull_isSpehOf_thetaSub
-- name    : GlobalTheory.ThetaPull.isSpehOf_thetaSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:40:32.297147+00:00
-- url     : https://prove2.me/theorems/8e5fa303-155c-5c95-83df-b1393c5ec369
-- title:
--   Theta Pull: is Speh Of theta Sub
-- statement:
--   The Theta Pull construction uses the is Speh Of theta Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNormalisedThetaSub.lean#L587-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNormalisedThetaSub.lean#L587-L613

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem GlobalTheory.ThetaPull.isSpehOf_thetaSub {N d : ℕ} {V : Submodule ℂ (Sm E N)} (hV : IsStable V) (hc : IsCsdGL V) {π : CuspSub E a}
    (h : IsSpehOf V π d) : IsSpehOf V (thetaSub π) d := by sorry
