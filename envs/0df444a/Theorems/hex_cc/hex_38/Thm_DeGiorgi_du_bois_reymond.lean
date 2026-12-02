-- Prove2me | Theorems.hex_cc.hex_38.Thm_DeGiorgi_du_bois_reymond
-- name    : DeGiorgi.du_bois_reymond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:22.718258+00:00
-- url     : https://prove2.me/theorems/cc387a26-4451-5094-abfd-11d4da4fbce8
-- title:
--   De Giorgi: du bois reymond
-- statement:
--   **Du Bois-Reymond lemma**: if `g ∈ L^1(a,b)` and `∫ g · φ' = 0` for all
--   smooth compactly supported `φ` in `(a,b)`, then `g` is constant a.e.
--
--   Proof (Evans, Appendix C): fix `ψ₀ ∈ C_c^∞(a,b)` with `∫ψ₀ = 1`, set `c = ∫g·ψ₀`.
--   For any test `η`, decompose `η = [η - (∫η)·ψ₀] + (∫η)·ψ₀`. The first part has zero
--   integral, hence is `φ'` for some test `φ` (antiderivative lemma). The hypothesis gives
--   `∫g·φ' = 0`, so `∫g·η = c·∫η`. Then `∫(g-c)·η = 0` for all test `η`, and the
--   fundamental lemma (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`) gives `g = c` a.e.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L321-L412
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L321-L412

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

theorem DeGiorgi.du_bois_reymond
    {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x in Ioo a b, g x * deriv φ x = 0) :
    ∃ C : ℝ, g =ᵐ[volume.restrict (Ioo a b)] fun _ => C := by sorry
