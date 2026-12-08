-- Prove2me | Theorems.hex_7c.hex_cb.Thm_OneHalfDeFinetti_example_II_9
-- name    : OneHalfDeFinetti.example_II_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:44.264008+00:00
-- url     : https://prove2.me/theorems/7ccb57f5-2f73-59d5-aa3b-7b90c81e97a1
-- title:
--   Example II.9 (corrected: normalised $|ij-ji\rangle$ in (8)): the $\wedge^n(\mathbb C^n)$ state and its two-site marginal at distance $\ge\frac12$ from $\mathcal P^2$
-- statement:
--   Let $n=d\ge2$ and $\xi^n=\frac1{n!}\sum_{\pi,\pi'}\operatorname{sign}(\pi)\operatorname{sign}(\pi')\,\pi|12\cdots n\rangle\langle12\cdots n|\pi'^\dagger$ on $(\mathbb C^n)^{\otimes n}$. Then
--
--   (i) $\xi^n$ is a permutation-invariant state and equals the normalised projector onto $\wedge^n(\mathbb C^n)$;
--
--   (ii) $\xi^2=\operatorname{tr}_{n-2}\xi^n=\frac2{n(n-1)}\sum_{i<j}|\psi_{ij}\rangle\langle\psi_{ij}|$ with $\psi_{ij}=(|ij\rangle-|ji\rangle)/\sqrt2$, the normalised projector onto $\wedge^2(\mathbb C^n)$;
--
--   (iii) every $\tau\in\mathcal P^2(\mathbb C^n)$ has $\tfrac12\|\xi^2-\tau\|_1\ge\tfrac12$.
--
--   Differences from the source:
--   - correction: (8): ξ² = (2/(n(n−1))) Σ_{i<j} |ij − ji⟩⟨ij − ji| → ψ_ij = (|ij⟩ − |ji⟩)/√2 normalised; reason: with unnormalised vectors the right side of (8) has trace 2, while the text calls it "the projector onto ∧²(C^n), i.e. the state"
--   - reading: n = d, n unspecified → n ≥ 2; reason: tracing out n − 2 systems and ∧²(C^n) need n ≥ 2
--   - encoding: |12⋯n⟩ → the basis vector of the index id : Fin n → Fin n (site s carries label s); reason: 0-based labels; same vector
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
-- source:
--   arXiv:quant-ph/0602130v4, Example II.9, p. 5

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Example II.9** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 5; Eq. (8) with normalised vectors). For `n = d ≥ 2`, the state
`ξ^n = (1/n!) ∑_{π,π′} sign(π) sign(π′) π|12⋯n⟩⟨12⋯n|π′†` on `(ℂ^n)^{⊗n}` (i) is a permutation-invariant state equal to
the normalised projector onto `∧^n(ℂ^n)`; (ii) its two-site marginal is
`ξ² = (2/(n(n−1))) ∑_{i<j} |ψ_{ij}⟩⟨ψ_{ij}|`, `ψ_{ij} = (|ij⟩ − |ji⟩)/√2`, the normalised projector onto `∧²(ℂ^n)`;
(iii) `ξ²` has distance at least `½` (half trace norm) from every state in `P²(ℂ^n)`. -/
theorem example_II_9 (n : ℕ) (hn : 2 ≤ n) :
    let ξ : Matrix (Fin n → Fin n) (Fin n → Fin n) ℂ :=
      ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), ∑ π' : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π' : ℤ) : ℂ)) •
          (permOp π * ketbra (Pi.single (id : Fin n → Fin n) (1 : ℂ)) * (permOp π')ᴴ)
    let ψ : Fin n → Fin n → (Fin 2 → Fin n) → ℂ := fun i j =>
      (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ • (Pi.single ![i, j] (1 : ℂ) - Pi.single ![j, i] (1 : ℂ))
    (WildeQIT.IsDensityOperator ξ ∧ IsPermInvariant ξ ∧
      ξ = ((antiProj (Fin n) n).trace)⁻¹ • antiProj (Fin n) n) ∧
    (marginal 2 ξ = (2 / ((n : ℂ) * ((n : ℂ) - 1))) •
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ketbra (ψ i j) ∧
      marginal 2 ξ = ((antiProj (Fin n) 2).trace)⁻¹ • antiProj (Fin n) 2) ∧
    (∀ τ ∈ tensorPowMix (Fin n) 2, (1 / 2 : ℝ) ≤ tdist (marginal 2 ξ) τ) := by sorry

end OneHalfDeFinetti
