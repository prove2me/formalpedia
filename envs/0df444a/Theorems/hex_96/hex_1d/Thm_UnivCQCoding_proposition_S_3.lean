-- Prove2me | Theorems.hex_96.hex_1d.Thm_UnivCQCoding_proposition_S_3
-- name    : UnivCQCoding.proposition_S_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:58.72132+00:00
-- url     : https://prove2.me/theorems/961dfe59-9670-5f8f-ad77-bd05a6893960
-- title:
--   Proposition S.3 — coding error ≥ half the pinched type-I error at level $2/M_n$
-- statement:
--   **Proposition S.3.** For any classical-quantum channel $W$ on $\mathbb C^d$, any fixed state $\sigma$, and every code (any block length $n$, $M$ messages, a list of codewords) with a unitary-invariant POVM decoder,
--
--   $$P_e^n\ge\frac12\min_{m}\alpha_{2/M}\big(\mathcal P_{\sigma^{\otimes n}}(\rho_{x^n(m)})\,\big\|\,\sigma^{\otimes n}\big).$$
--
--   Differences from the source:
--   - generalization: codes of the paper (constant composition, p. 2) → any list of codewords; reason: the proof (B10)-(B12) never uses the composition; constant-composition codes are a special case
--   - encoding: $\alpha_\mu$ defined for $0<\mu<1$ (B2), used at $\mu=2/M_n$ → the formula (B2) for every $\mu>0$; reason: for $\mu\ge1$ the value is $0$ and the bound is trivial; same instances otherwise
--   - encoding: $\min_m$ → infimum over the finitely many messages; reason: same value
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.3, p. 12

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.3** (arXiv:2610.01941v1, Proposition S.3, p. 12). For any classical-quantum
channel `W`, any fixed quantum state `σ`, and every code with a unitary-invariant decoder, the
decoding error probability satisfies
`P_e^n ≥ (1/2) min_{m} α_{2/Mₙ}(𝒫_{σ^{⊗n}}(ρ_{xⁿ(m)}) ‖ σ^{⊗n})` (B9).

Any block length `n`, any number `M` of messages, any list of codewords (constant composition is
not required), any POVM decoder that is unitary invariant (eq. (4)). `α_μ` is (B2), used at
`μ = 2/M` (its value is `0` when `2/M ≥ 1`). -/
theorem proposition_S_3 {X : Type*} [Fintype X] (d n M : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsDensity σ)
    (word : Fin M → Fin n → X) (dec : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hdec : IsPOVM dec) (hinv : IsUnitaryInvariant dec) :
    (1 / 2 : ℝ) * (⨅ m, alphaMu (2 / (M : ℝ)) (pinch (tensorPow σ n) (chanOut W (word m)))
        (tensorPow σ n)) ≤ errProb W word dec := by sorry

end UnivCQCoding
