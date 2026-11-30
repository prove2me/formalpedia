-- Prove2me | Theorems.hex_c9.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_pint_contDiffOn
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.pint_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:02.138299+00:00
-- url     : https://prove2.me/theorems/c99a01b2-e5b2-5457-aedd-7fffdbb799ec
-- title:
--   Smooth A: pint cont Diff On
-- statement:
--   The Smooth A construction uses the pint cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L191-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L191-L206

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {U K : Set (Mt k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.pint_contDiffOn (hμK : ∀ S : Set (Mt k r), IsCompact S → μ S < ∞) (hG : μ (GV k r)ᶜ = 0)
    (hh : AEStronglyMeasurable h μ) (hMh : ∀ᵐ y ∂μ, |h y| ≤ Mh) (hU : IsOpen U) (hK : IsCompact K) :
    ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Mt k r × Mt k r → E),
      ContDiff ℝ ninf Ψ →
      (∀ g ∈ U, ∀ y : Mt k r, (Matrix.of y : Mat k r) ∈ GV k r → y ∉ K → Ψ (g, y) = 0) →
      ContDiffOn ℝ n (fun g => ∫ y, h y • Ψ (g, y) ∂μ) U
  := by sorry
