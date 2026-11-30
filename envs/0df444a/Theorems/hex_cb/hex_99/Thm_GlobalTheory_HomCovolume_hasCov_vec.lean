-- Prove2me | Theorems.hex_cb.hex_99.Thm_GlobalTheory_HomCovolume_hasCov_vec
-- name    : GlobalTheory.HomCovolume.hasCov_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:07.185627+00:00
-- url     : https://prove2.me/theorems/cb99063c-9f90-5cf0-9014-4ccf0636a7ff
-- title:
--   Hom Covolume: has Cov vec
-- statement:
--   The Hom Covolume construction uses the has Cov vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L285-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L285-L312

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HomCovolume.hasCov_vec (hE : IsTotallyComplex E) {j : ℕ} (c : Fin j → FractionalIdeal (𝓞 E)⁰ E)
    (hc : ∀ i, c i ≠ 0) :
    ∃ L : Submodule ℤ (InfinitePlace E → Fin j → ℂ),
      (∀ z, z ∈ L ↔ ∀ i, ∃ y ∈ c i, ∀ w, z w i = w.embedding y) ∧
      HasCov volume L (∏ i, (FractionalIdeal.absNorm (c i) : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) := by sorry
