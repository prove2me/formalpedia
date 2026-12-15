-- Prove2me | Theorems.hex_52.hex_cb.Thm_RobustLindbladLearn_lemma_3_7
-- name    : RobustLindbladLearn.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:26.703593+00:00
-- url     : https://prove2.me/theorems/52cb143c-5931-5c92-a57e-e7db62e6f3f0
-- title:
--   Lemma 3.7 — threshold-before-inversion: ‖χ̂−χ‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ, deg(χ̂) = O_k(r_τ + β_τ/ν)
-- statement:
--   Lemma 3.7 (Threshold-before-inversion estimate), arXiv:2606.23652v2, p. 18. Let χ be any array on I°_k and y = Zχ. Suppose ν > 0 and ‖ŷ − y‖_∞ ≤ ν on I°_k, and set ỹ_v = ŷ_v 1{|ŷ_v| > 2ν}, χ̂ = Z⁻¹ỹ. For every τ > 0: (26) ‖χ̂ − χ‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ; (27) deg(χ̂) ≤ 4^k (r_τ + β_τ/ν); and if Ψχ = (h, G) has real h and Hermitian G (as for every generator), the symmetrized physical estimate x̂ = (Re ĥ, (Ĝ + Ĝ†)/2), (ĥ, Ĝ) = Ψχ̂, satisfies ‖(2(x̂_h − h), x̂_G − G)‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ and deg(x̂) ≤ 2·4^k (r_τ + β_τ/ν).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - generalization: χ the coefficients of the unknown generator, y = Zχ → any array χ on I°_k; the physical clause for arrays with real h and Hermitian G (as for every generator); reason: the proof uses only y = Zχ and the realness/Hermiticity of (h, G); specializes to generators
--   - reading: deg(χ̂) = O_k(r_τ + β_τ/ν); "increase the degree by at most a factor of two" → deg(χ̂) ≤ 4^k(r_τ + β_τ/ν) and deg(x̂) ≤ 2·4^k(r_τ + β_τ/ν); reason: the constant 4^k is the one the proof gives (two column bounds 2^k)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.7, p. 18

import Mathlib
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.7 (Threshold-before-inversion estimate), arXiv:2606.23652v2, p. 18. Let `χ` be any
array on `I°_k` and `y = Zχ`. Suppose `ν > 0` and `‖ŷ − y‖_∞ ≤ ν` on `I°_k`, and set
`ỹ_v = ŷ_v 1{|ŷ_v| > 2ν}`, `χ̂ = Z⁻¹ỹ`. For every `τ > 0`:
(26) `‖χ̂ − χ‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ`; (27) `deg(χ̂) ≤ 4^k (r_τ + β_τ/ν)`; and if
`Ψχ = (h, G)` has real `h` and Hermitian `G` (as for every generator), the symmetrized physical
estimate `x̂ = (Re ĥ, (Ĝ + Ĝ†)/2)`, `(ĥ, Ĝ) = Ψχ̂`, satisfies
`‖(2(x̂_h − h), x̂_G − G)‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ` and `deg(x̂) ≤ 2·4^k (r_τ + β_τ/ν)`. -/
theorem lemma_3_7 (n k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n)
    (hy : ∀ v ∈ Iok n k, ‖yh v.1 v.2 - Zmap k χ v.1 v.2‖ ≤ ν) (τ : ℝ) (hτ : 0 < τ) :
    locNormChi k (thrInvChi k ν yh - χ) ≤
        3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
    (degChi k (thrInvChi k ν yh) : ℝ) ≤ 4 ^ k * (rT k χ τ + betaT k χ τ / ν) ∧
    ((∀ P ∈ hIdx n k, ((extract χ).1 P).im = 0) →
      (∀ v ∈ GIdx n k, (extract χ).2 v.2 v.1 = star ((extract χ).2 v.1 v.2)) →
      locNorm k (dblH ((thrInvert k ν yh).2 - extract χ)) ≤
          3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
      (cdeg k (thrInvert k ν yh).2 : ℝ) ≤ 2 * 4 ^ k * (rT k χ τ + betaT k χ τ / ν)) := by sorry

end RobustLindbladLearn
