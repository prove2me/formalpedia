-- Prove2me | Theorems.hex_54.hex_87.Thm_GlobalTheory_ThetaGrowth_lintegral_real_le
-- name    : GlobalTheory.ThetaGrowth.lintegral_real_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:13:33.701952+00:00
-- url     : https://prove2.me/theorems/5487d68b-2617-5952-b884-0b57e197565f
-- title:
--   Theta Growth: lintegral real le
-- statement:
--   The Theta Growth construction uses the lintegral real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralCompactLe.lean#L103-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralCompactLe.lean#L103-L142

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology Pointwise ENNReal
open GlobalTheory GlobalTheory.ThetaGrowth

theorem GlobalTheory.ThetaGrowth.lintegral_real_le {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {N : ℕ} (ι : (Fin N → ℝ) →+ G)
    (π : G →+ (Fin N → ℝ)) (hι : Continuous ι) (hπ : Continuous π) (hπι : ∀ t, π (ι t) = t) {K₀ : Set G}
    (hK₀ : IsCompact K₀) (h0 : K₀ ∈ 𝓝 (0 : G)) {B : Set (Fin N → ℝ)} (hB : IsCompact B) :
    ∃ (c : NNReal) (K : Set G), IsCompact K ∧ ∀ φ : G → ℝ≥0∞, Measurable φ →
      (∀ w, w - ι (π w) ∈ K₀ → φ w = φ (ι (π w))) → ∫⁻ t in B, φ (ι t) ≤ c * ∫⁻ w in K, φ w ∂μ := by sorry
