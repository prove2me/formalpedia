-- Prove2me | Theorems.hex_5b.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_exists_chart_449ccfca8ee4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_exists_chart_449ccfca8ee4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:34:03.853852+00:00
-- url     : https://prove2.me/theorems/5b284d31-f879-4c71-bc78-a853c69d68d2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound exists chart 449ccfca8ee4: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound exists chart 449ccfca8ee4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound exists chart 449ccfca8ee4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound exists chart 449ccfca8ee4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L30-L48

import Mathlib
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPrimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_exists_chart_449ccfca8ee4 (V : ValuationSubring Ω) {y : (Σ k, ι k) → Ω}
    (hblk : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) :
    ∃ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) ∧ ∀ q : Σ k, ι k, y q / y ⟨q.1, c q.1⟩ ∈ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPrimeBound».«exists_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_exists_chart_449ccfca8ee4
