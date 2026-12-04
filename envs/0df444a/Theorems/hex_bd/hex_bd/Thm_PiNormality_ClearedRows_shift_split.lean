-- Prove2me | Theorems.hex_bd.hex_bd.Thm_PiNormality_ClearedRows_shift_split
-- name    : PiNormality.ClearedRows.shift_split
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:27:12.60183+00:00
-- url     : https://prove2.me/theorems/bdbdf91f-f25b-5d74-b61c-42d4944440d9
-- title:
--   Separating center and polynomial factors in the translation expansion
-- statement:
--   For a finite exponent set containing the relevant translated coefficients, the shifted polynomial product expands into terms indexed by an intermediate exponent $a$. Its center factor, binomial coefficients, and scalar powers multiply the polynomial product with exponents $a_i-\beta_i$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L62-L92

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

theorem PiNormality.ClearedRows.shift_split {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    RowTranslation.shiftCoefficient
      (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
      (exponentVector β) (exponentVector α) =
    ∑ a ∈ S, Polynomial.C (centerFactor z a α *
          (∏ i, ((a i).choose (β i) : ℂ)) * ∏ i, q i ^ (a i - β i)) *
        ∏ i, G i ^ (a i - β i) := by sorry
