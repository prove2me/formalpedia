-- Prove2me | Theorems.hex_bc.hex_a7.Thm_UpperTheory_ConvolutionTheory_Loc_quotDesc
-- name    : UpperTheory.ConvolutionTheory.Loc.quotDesc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:41:43.043216+00:00
-- url     : https://prove2.me/theorems/bca70a33-89ce-5809-8862-78de461fd19e
-- title:
--   Loc: quot Desc
-- statement:
--   The Loc construction uses the quot Desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/QuotDesc.lean#L167-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/QuotDesc.lean#L167-L206

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open scoped ENNReal NNReal Pointwise

theorem UpperTheory.ConvolutionTheory.Loc.quotDesc :
    ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
        [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (j : H →* G), Topology.IsClosedEmbedding j →
      ∀ (μG : Measure G) (μH : Measure H), μG.IsHaarMeasure → μG.IsMulRightInvariant → μH.IsHaarMeasure → μH.IsMulRightInvariant →
      ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (S : Subgroup G) (T : Subgroup H) (μS : Measure S) (μT : Measure T), IsClosed (T : Set H) → S = T.map j →
        μT.IsHaarMeasure → μT.IsInvInvariant → Measure.map (fun s : S => (s : G)) μS = Measure.map (fun t : T => j t) μT →
      ∀ Φ : G → ℂ, Continuous Φ → (∀ s ∈ S, ∀ g, Φ (s * g) = Φ g) → (∀ g, Φ g ≠ 0 → ∃ h, ∃ κ ∈ K, g = j h * κ) →
        (∃ D : Set G, IsCompact D ∧ ∀ g, Φ g ≠ 0 → ∃ s ∈ S, ∃ d ∈ D, g = s * d) →
        quotIntegral μG S μS Φ = (((μH (K.comap j)).toReal⁻¹ : ℝ) : ℂ) * quotIntegral μH T μT fun h => ∫ κ in (K : Set G), Φ (j h * κ) ∂μG := by sorry
