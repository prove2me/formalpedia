-- Prove2me | Theorems.hex_96.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_vanish_core
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.vanish_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:23.938396+00:00
-- url     : https://prove2.me/theorems/96283028-7305-56e0-8450-4c71de491bd1
-- title:
--   Top H: vanish core
-- statement:
--   The Top H construction uses the vanish core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntIntegrableOf.lean#L232-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntIntegrableOf.lean#L232-L263

import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_a2.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntIntegrableOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.vanish_core (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hGN : GNIntSharp)
    (ha0 : 0 ≤ X.a) {d b : ℝ} (hd : 0 < d) (hb0 : 0 ≤ b) (hab : AB k r ≤ X.a - b)
    (Λ : X.Hs → ℂ)
    (hlm : AEStronglyMeasurable (fun y : Mt k r => Λ (X.σ (Matrix.of y) X.w)) D.μG)
    (hlb : ∃ C : ℝ, ∀ y ∈ GV k r, ‖Λ (X.σ y X.w)‖ ≤ C * gN y ^ b)
    (hR : ∀ u ∈ Vfl X, Λ u = (d : ℂ) *
      ∫ y : Mt k r, ⟪X.σ (Matrix.of y) X.w, u⟫_ℂ * Λ (X.σ (Matrix.of y) X.w) ∂D.μG)
    (h0 : ∀ φ : Mat k r → ℂ, IsTestG φ → Λ (sigInt D X φ X.w) = 0) :
    ∀ u ∈ Vfl X, Λ u = 0 := by sorry
