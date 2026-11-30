-- Prove2me | Theorems.hex_a1.hex_13.Thm_GlobalTheory_MomCrit_jet_eq_monoJet
-- name    : GlobalTheory.MomCrit.jet_eq_monoJet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:56.620786+00:00
-- url     : https://prove2.me/theorems/a11368ae-97e9-48b3-8f90-ebd9a04890b8
-- title:
--   Mom Crit: jet eq mono Jet
-- statement:
--   The Mom Crit construction uses the jet eq mono Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L199-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L199-L211

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomCrit.jet_eq_monoJet {κ : Type} [Fintype κ] {v : κ → V} {G : V → ℂ} (hG : ContDiff ℂ ⊤ G) {k : ℕ}
    (j : Fin k → κ) (m : κ →₀ ℕ) (hm : Finsupp.toMultiset m = ↑(List.ofFn j)) :
    iteratedFDeriv ℂ k G 0 (fun l => v (j l)) = monoJet v G m := by sorry
