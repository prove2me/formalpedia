-- Prove2me | Theorems.hex_9b.hex_2c.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_hs_point
-- name    : Formalism.MainNotions.DiscreteSeriesInnerProducts.hs_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:21:14.72659+00:00
-- url     : https://prove2.me/theorems/9b2ceb7e-ffbd-5985-8850-1615d5c38662
-- title:
--   Discrete Series Inner Products: hs point
-- statement:
--   The Discrete Series Inner Products construction uses the hs point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ExpansionFromLemmaB.lean#L123-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ExpansionFromLemmaB.lean#L123-L154

import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesInnerProducts
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}

theorem Formalism.MainNotions.DiscreteSeriesInnerProducts.hs_point {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (hσ : IsDSHpk k r ε lam σ) (P : H →L[ℂ] Wp) (Q : Wq →L[ℂ] H) (A : Wp →L[ℂ] Wp) (C : Wq →L[ℂ] Wq) (τ : ℂ)
    {a b x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ UH (Hpk k r)) (hb : b ∈ UH (Hpk k r)) (hx : x ∈ UH (Hpk k r)) :
    hsInner (P.comp ((σ x).comp Q)) (τ • ((ContinuousLinearMap.adjoint A).comp ((P.comp ((σ (a⁻¹ * x * b)).comp Q)).comp C))) =
      star τ * ∑ i, ∑ c, ⟪ContinuousLinearMap.adjoint P (stdOrthonormalBasis ℂ Wp c), σ x (Q (stdOrthonormalBasis ℂ Wq i))⟫_ℂ *
        star ⟪σ a (ContinuousLinearMap.adjoint P (A (stdOrthonormalBasis ℂ Wp c))),
          σ x (σ b (Q (C (stdOrthonormalBasis ℂ Wq i))))⟫_ℂ := by sorry
