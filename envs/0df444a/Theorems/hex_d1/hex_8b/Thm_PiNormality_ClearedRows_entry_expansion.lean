-- Prove2me | Theorems.hex_d1.hex_8b.Thm_PiNormality_ClearedRows_entry_expansion
-- name    : PiNormality.ClearedRows.entry_expansion
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:02:27.22582+00:00
-- url     : https://prove2.me/theorems/d18b279d-901d-5c50-b8be-4414049c44c0
-- title:
--   Coefficient expansion of a translated interpolation entry
-- statement:
--   Expanding a translated interpolation entry groups terms by the intermediate multivariate exponent and the two univariate degrees summing to the requested degree. This separates polynomial coefficients from the center and column factors.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L94-L120

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedRows

theorem PiNormality.ClearedRows.entry_expansion {m : ℕ} (r q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r (fun i => Polynomial.C (q i) * G i) j s β h α =
      ∑ a ∈ S, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, q i ^ (a i - β i)) *
          (∏ i, G i ^ (a i - β i)).coeff kl.2) *
        ((h.choose kl.1 : ℂ) * centerFactor (fun i => (j : ℂ) * r i) a α) := by sorry
