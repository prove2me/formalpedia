-- Prove2me | Theorems.hex_69.hex_70.Thm_DeGiorgi_stampacchia_1d
-- name    : DeGiorgi.stampacchia_1d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:38.296897+00:00
-- url     : https://prove2.me/theorems/69702c38-ee6a-5c69-8c9f-c06d6536f9ec
-- title:
--   De Giorgi: stampacchia 1d
-- statement:
--   **1D Stampacchia for W^{1,1}**: the weak derivative `g` vanishes a.e. on `{u = 0}`.
--
--   Proof: replace `u` by its AC representative `F` (from `w11_ae_eq_ac_representative`).
--   Then `F' = g` a.e. by the FTC. Apply `deriv_eq_zero_ae_on_zeroSet` to `F`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L461-L499
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L461-L499

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.stampacchia_1d {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, u x * deriv φ x = -∫ x in Ioo a b, g x * φ x) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)), u x = 0 → g x = 0 := by sorry
