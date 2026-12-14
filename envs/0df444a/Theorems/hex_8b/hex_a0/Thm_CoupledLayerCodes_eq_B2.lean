-- Prove2me | Theorems.hex_8b.hex_a0.Thm_CoupledLayerCodes_eq_B2
-- name    : CoupledLayerCodes.eq_B2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:41.917512+00:00
-- url     : https://prove2.me/theorems/8ba08b6c-5c2b-5a06-be51-322a622a87e3
-- title:
--   Eq. (B2): the symplectic double carries the e − m symmetry as a pure permutation
-- statement:
--   Let $G$ act from the right on the qubits with onsite unitary $U_g=h^{\gamma(g)}$, $\gamma:G\to\mathbb Z_2$ a homomorphism (an e − m symmetry). Define $q(a)\cdot g:=(q\cdot g)(a+\gamma(g))$ on the doubled qubits $Q\times\mathbb Z_2$. This is a right action, free when the original action is free, and for every Pauli operator $s$ (with $s\cdot g=\mathcal U_g(s)$)
--   $$\omega_X(s)\cdot g=\omega_X(s\cdot g)\quad\text{(B2)},\qquad\omega_Z(s)\cdot g=\omega_Z(s\cdot g),$$
--   so $\omega(S)$ inherits the symmetry of $S$ by pure permutation.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: (B2) for stabilizers s of an e − m symmetric code → stated for every Pauli operator s; reason: the two-case computation on p. 34 uses no property of s
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Eq. (B2), p. 34

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **Eq. (B2)** (arXiv:2608.10069v1, Appendix B.1, pp. 33–34).
If `G` acts on the qubits with onsite unitary `U_g = h^{γ(g)}` (an e − m symmetry), then the induced
action `q(a) · g := (q · g)(a + γ(g))` on the doubled qubits is a pure permutation, it is a free right
action whenever the original one is, and `ω_X(s) · g = ω_X(s · g)` (B2), and similarly
`ω_Z(s) · g = ω_Z(s · g)`, for every Pauli operator `s` (with `s · g = 𝒰_g(s)`); so `ω(S)` inherits
the symmetry of `S` by pure permutation. -/
theorem eq_B2 {G Q : Type*} [Group G] (act : Q → G → Q) (γ : G →* Multiplicative (ZMod 2))
    (hact : IsRightAction act) (hfree : IsFreeRight act) :
    IsRightAction (dblAct act γ) ∧ IsFreeRight (dblAct act γ) ∧
    ∀ (P : Pauli Q) (g : G),
      relabel (fun p => dblAct act γ p g) (omegaX P) = omegaX (actR act (emCliff γ) g P) ∧
      relabel (fun p => dblAct act γ p g) (omegaZ P) = omegaZ (actR act (emCliff γ) g P) := by sorry

end CoupledLayerCodes
