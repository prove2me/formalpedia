-- Prove2me | Theorems.hex_d7.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_fixed_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.fixed_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:47.889695+00:00
-- url     : https://prove2.me/theorems/d7193d54-35e4-598a-9685-f1e40d73a9ef
-- title:
--   Harmonic Eigen Criterion: fixed iff
-- statement:
--   The Harmonic Eigen Criterion construction uses the fixed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L124-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L124-L152

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.fixed_iff (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)]
    (k : Type) [Field k] [CharZero k] (R : Type) [CommRing R] [Algebra R k] (d : ℕ) (B : FB R d (𝓞 E))
    (w0 : 𝓞 E) (r : (E →+* k) → ℕ) :
    (∀ (u : (Σ τ : E →+* k, Fin (r τ)) → Fin d → k),
      (∀ τ : E →+* k, LinearIndependent k (fun i : Fin (r τ) => u ⟨τ, i⟩) ∧
        Submodule.span k (Set.range fun i : Fin (r τ) => u ⟨τ, i⟩) = BalancedFrameGauge.lieEigen k B τ) →
      ∀ (n N : ℕ) (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k), BalancedFrameGauge.IsHarmonic r P →
      ∀ (h h' : PS k 2 d), B.IsCanonGauge k h → BalancedFrameGauge.IsBalancedGauge k B h' →
      ∀ f : PS k n d, BalancedFrameGauge.valCols k B h w0 N f u P = BalancedFrameGauge.valCols k B h' w0 N f u P) ↔
    (∀ (u : ∀ τ : E →+* k, Module.Basis (Fin (r τ)) k (BiadditiveBalancedSeries.lieEig B τ))
      (n N : ℕ) (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k),
      BiadditiveBalancedSeries.IsHarmonic r P →
      ∀ (f : PS k n d) (hc g : PS k 2 d), B.IsCanonGauge k hc → BiadditiveBalancedSeries.IsBiaddBalanced B k g →
        BiadditiveBalancedSeries.frameVal B k g w0 N f (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P =
          BiadditiveBalancedSeries.frameVal B k hc w0 N f
            (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P) := by sorry
