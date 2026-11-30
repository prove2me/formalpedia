-- Prove2me | Theorems.hex_60.hex_5f.Thm_RamanujanLiftTower136_Tower_dyadic_completion_facts
-- name    : RamanujanLiftTower136.Tower.dyadic_completion_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:33.129812+00:00
-- url     : https://prove2.me/theorems/605f879b-28e2-5a46-9e5b-7789d663b466
-- title:
--   Dyadic completion (3.4): $F\hookrightarrow\mathbb Q_2$ ring map, $|\eta|_2=\frac12$, $|\rho|_2=1$, $\det\psi=\mathrm{nrd}$
-- statement:
--   This formalizes the concrete description (3.4) of the completion of $F=\mathbb Q(\sqrt{17})$ at $Q$, together with the determinant property of the splitting (3.8).
--
--   **Setting.** Let $\alpha\in\mathbb Z_2$ be the even root of $X^2+3X-2$. The dyadic embedding sends $a+b\sqrt{17}\mapsto a+b(2\alpha+3)$; equivalently, $\omega$ goes to the even root $\alpha+2$ of $X^2-X-4$.
--
--   **Statement.**
--
--   1. **Ring homomorphism.** The dyadic embedding $F\to\mathbb Q_2$ is additive and multiplicative, and sends $1$ to $1$. Its image of $\sqrt{17}$ squares to $17$:
--   $$(2\alpha+3)^2=17 .$$
--
--   2. **Valuations of $\eta$ and $\rho$.** In these coordinates
--   $$|\eta|_2=\tfrac12,\qquad |\rho|_2=1 .$$
--   So $\eta=\omega+2$ is a uniformizer at $Q=(\eta)$ and $\rho=3-\omega$ is odd. This is why divisibility by $Q^k$ becomes divisibility by $2^k$.
--
--   3. **Reduced norm is determinant.** For the splitting $\psi:D\to M_2(\mathbb Q_2)$ of Proposition 3.1 and every $y\in D$,
--   $$\det\psi(y)=\operatorname{nrd}(y),\qquad \psi(y)\,\psi(\bar y)=\operatorname{nrd}(y)\cdot I ,$$
--   with $\operatorname{nrd}(y)$ viewed in $\mathbb Q_2$ through the dyadic embedding.
--
--   **Formalization Note** `embedDyadic`, `psi`, `eta`, `rho`, `r`, `nrd` and `conjugate` are the platform definitions; $\alpha$ is the platform's `alpha`, the selected even root.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.3 equation (3.4): 'Sending ω to that even root embeds F in Q2 and realizes F_Q ≃ Q2, O_{F,Q} ≃ Z2, Q O_{F,Q} = 2Z2 ... In these coordinates ρ is odd and η = 2/ρ has valuation one'; Section 3.4 / Proposition 3.1 (splitting ψ, reduced norm is determinant)

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem dyadic_completion_facts :
    (∀ x y : F, embedDyadic (x + y) = embedDyadic x + embedDyadic y) ∧
    (∀ x y : F, embedDyadic (x * y) = embedDyadic x * embedDyadic y) ∧
    embedDyadic 1 = 1 ∧
    embedDyadic r ^ 2 = 17 ∧
    ‖embedDyadic eta‖ = 1 / 2 ∧
    ‖embedDyadic rho‖ = 1 ∧
    (∀ y : D, Matrix.det (psi y) = embedDyadic (nrd y)) ∧
    (∀ y : D, psi y * psi (conjugate y) = embedDyadic (nrd y) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) := by sorry
end RamanujanLiftTower136.Tower
