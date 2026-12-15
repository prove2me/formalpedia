-- Prove2me | Theorems.hex_cb.hex_eb.Thm_PhiFourQSim_proposition_3
-- name    : PhiFourQSim.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:48.804624+00:00
-- url     : https://prove2.me/theorems/cbeb8a2b-9453-58a5-964a-7bfc763f2206
-- title:
--   Proposition 3 — for $m_0^2>0$, $\lambda_0\ge0$ and $\langle H\rangle\le E$: $\langle\phi(x)^2\rangle\le 2E/(a^dm_0^2)$ and $\langle\pi(x)^2\rangle\le 2E/a^d$
-- statement:
--   Let $H$ be the lattice $\phi^4$ Hamiltonian of Eq. (15) on a finite lattice $\Omega$ with spacing $a>0$ in $d$ dimensions, with bare parameters $m_0^2>0$ and $\lambda_0\ge0$, Hermitian field operators $\phi(x),\pi(x)$ and any real finite-difference stencil. Let $E\in\mathbb R$ and let $\psi$ be any state with $\langle\psi|H|\psi\rangle\le E$. Then for every $x\in\Omega$,
--   $$\langle\psi|\phi(x)^2|\psi\rangle\le\frac{2E}{a^dm_0^2}\quad(45),\qquad \langle\psi|\pi(x)^2|\psi\rangle\le\frac{2E}{a^d}\quad(46).$$
--
--   Differences from the source:
--   - generalization: Ω = aℤ^d_L̂, the L̂×…×L̂ periodic lattice (p. 5) → any finite type Ω of sites; reason: the statement and proof use Ω only as a finite index set; the periodic lattice Fin d → ZMod L̂ is a Fintype, so the Lean statement specializes to it
--   - generalization: ∇_aφ a finite-difference operator, not further specified (p. 5) → (∇_aφ)²(x) = Σ_j (Σ_y c(x,j,y) φ(y))² for an arbitrary real stencil c : Ω → Fin d → Ω → ℝ; reason: every finite difference of the field is a real linear combination of the φ(y); the nearest-neighbour difference (φ(x+ae_j) − φ(x))/a (PhiFourQSim.nearestNeighbourStencil) is one choice of c
--   - generalization: φ(x), π(x) Hermitian operators on wavefunctions ψ(φ_1,…,φ_V) with [φ(x), π(y)] = i a^{-d} δ_{x,y} 1 (Eq. (2), p. 5; Eq. (26), p. 22) → φ x, π x any symmetric ℂ-linear maps K → K on a complex inner-product space K; the commutation relation (2) is not assumed; reason: the proof never uses (2); the paper's model (multiplication by φ_x and −i a^{-d} ∂/∂φ_x on Schwartz functions in L²(ℝ^Ω), which satisfy (2) there) is an instance
--   - reading: a state |ψ⟩ of the field with ⟨ψ|H|ψ⟩ ≤ E, and the expectation values ⟨ψ|φ(x)²|ψ⟩, ⟨ψ|π(x)²|ψ⟩ → a unit vector ψ in the common invariant domain K of the field operators; ⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫ (PhiFourQSim.expect); reason: the paper does not specify operator domains; ⟨ψ|H|ψ⟩ and the moments are defined for ψ in such a domain, states are normalized (p. 22), and ⟪ψ, Aψ⟫ is real for symmetric A, so the real part loses nothing
--   - encoding: m_0² (a real bare parameter that may be ≤ 0), m_0⁴, 4! → m0sq : ℝ, m0sq ^ 2, 24; reason: Lean convention; m_0² is a parameter, not the square of a real number; same instances
-- source:
--   arXiv:1111.3633v2, Proposition 3, p. 25

import Mathlib
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian

set_option autoImplicit false

namespace PhiFourQSim

/-- **Proposition 3** (arXiv:1111.3633v2, Proposition 3, p. 25). Let `H` be the lattice φ⁴
Hamiltonian of Eq. (15) with `m₀² > 0` and `λ₀ ≥ 0`, and let `ψ` be a state with
`⟨ψ|H|ψ⟩ ≤ E`. Then for every site `x`,
`⟨ψ|φ(x)²|ψ⟩ ≤ 2E/(a^d m₀²)` (45) and `⟨ψ|π(x)²|ψ⟩ ≤ 2E/a^d` (46).

**Formalization Note** The lattice is any finite type `Ω`, the finite difference any real
stencil `c`, the field operators any symmetric `ℂ`-linear maps `φ(x), π(x)` on a common invariant
domain `K` (the canonical commutation relations (2) are not assumed: the proof does not use them);
a state is a unit vector `ψ ∈ K`; `⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫`. -/
theorem proposition_3 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : 0 < m0sq) (hlam : 0 ≤ lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤ 2 * E / (a ^ d * m0sq) ∧
    expect (π x ^ 2) ψ ≤ 2 * E / a ^ d := by sorry

end PhiFourQSim
