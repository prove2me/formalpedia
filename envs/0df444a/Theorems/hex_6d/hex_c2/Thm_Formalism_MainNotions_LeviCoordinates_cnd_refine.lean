-- Prove2me | Theorems.hex_6d.hex_c2.Thm_Formalism_MainNotions_LeviCoordinates_cnd_refine
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_refine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:17.868969+00:00
-- url     : https://prove2.me/theorems/6dc2391a-bb82-536a-9510-9594c9cf39c2
-- title:
--   Levi Coordinates: cnd refine
-- statement:
--   The Levi Coordinates construction uses the cnd refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndRefine.lean#L12-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndRefine.lean#L12-L79

import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)

theorem Formalism.MainNotions.LeviCoordinates.cnd_refine (C : ℝ) (hC : 1 ≤ C) (n q f : ℕ) (hq : 1 ≤ q) (hf : 1 ≤ f)
    (rd g b τ₁ D volK Kxx : ℝ) (hrd : 1 ≤ rd) (hg : 1 ≤ g) (hτ : 0 < τ₁) (hτ2 : τ₁ < 1 / 2) (hD : 0 ≤ D)
    (hvK : 0 < volK) (a : ℕ) (τ : ℕ → ℝ) (ha : 1 ≤ a) (haq : a ≤ q) (hpos : ∀ i, 0 < τ i)
    (htop : τ (a + 1) = 1 / 2) (h1 : τ 1 = τ₁)
    (H : ∀ b' : ℕ, 1 ≤ b' → b' ≤ a → ∃ (ρ : ℝ) (s : ℕ → ℝ) (mult : ℝ), 0 ≤ ρ ∧
      ρ ≤ C * (n : ℝ) ^ 2 * (f : ℝ) * g * rd * (τ b' / τ (b' + 1)) ∧ (∀ P, 0 ≤ s P) ∧ Kxx ≤ s 0 ^ 2 ∧
      (∀ P < P0 n q f, s P ≤ ρ * Real.sqrt ((n : ℝ) ^ 2 * (f : ℝ)) * (C * (n : ℝ) * (b ^ 2 + (P : ℝ) * (n : ℝ))) * s (P + 1)) ∧
      s (P0 n q f) ^ 2 ≤ (4 / (1 / (C * (n : ℝ) * b1 n q f b))) ^ (n ^ 2 * f) * mult * (D / volK) ∧
      mult ≤ (C * Real.sqrt (n : ℝ) / τ₁ ^ 2) ^ (2 * n ^ 2 * f)) :
    ∃ ρ Bs : ℝ, 0 ≤ ρ ∧ ρ ≤ (4 * C) * (n : ℝ) ^ 2 * (f : ℝ) * g * rd * (2 * τ₁) ^ (1 / (q : ℝ)) ∧
      Kxx ≤ ((4 * C) * ρ * (n : ℝ) ^ 2 * (f : ℝ) * b1 n q f b) ^ (2 * P0 n q f) * Bs ∧
      Bs ≤ D * volK⁻¹ * ((4 * C) * (n : ℝ) ^ 2 * b1 n q f b) ^ (n ^ 2 * f) * ((4 * C) / τ₁) ^ (4 * n ^ 2 * f) := by sorry
