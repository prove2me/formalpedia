-- Prove2me | Theorems.hex_ae.hex_17.Thm_GaloisQudits_Review_dual_basis_props
-- name    : GaloisQudits.Review.dual_basis_props
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:48.706464+00:00
-- url     : https://prove2.me/theorems/ae17f390-9017-563a-8e73-871f1ed65797
-- title:
--   Sec. 3.1, Eqs. (53)-(56) — dual bases and the trace pairing
-- statement:
--   Let $B=(\eta_i)_{i<s}$ be an $\mathbb F_2$-basis of $\mathbb F_q$. Then:
--
--   1. there is a unique family $(\mu_j)_{j<s}$ with $\operatorname{tr}(\eta_i\mu_j)=\delta_{ij}$, the dual basis $B^*$;
--   2. the dual basis $B^*$ of the mission satisfies $\operatorname{tr}(\eta_i\mu_j)=\delta_{ij}$;
--   3. for all $\beta,\gamma\in\mathbb F_q$,
--   $$\operatorname{tr}(\beta\gamma)=D_B(\beta)\cdot D_{B^*}(\gamma),$$
--   with the standard inner product of $\mathbb F_2^s$ on the right;
--   4. if $B$ is self-dual ($\operatorname{tr}(\eta_i\eta_j)=\delta_{ij}$), then $D_B(\eta)_i=\operatorname{tr}(\eta\eta_i)$ for every $\eta$ and $i$.
--
--   Item 3 is the identity that makes $Z$-type objects map with $B^*$ in Sec. 3.
--
--   **Formalization Note** The existence of a self-dual basis for every $q=2^s$ is quoted from [MP13] and is not part of this milestone.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
--   - generalization: "Given any basis B, it has a dual basis" → existence and uniqueness of the family with tr(η_i µ_j) = δ_ij; reason: uniqueness makes "the" dual basis well defined; existence is the source claim
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 3.1, Eqs. (53)-(56), p. 12

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 3.1, Eqs. (53)-(56) (arXiv:2605.18981v1, p. 12): every `F₂`-basis `B` of `F_q` has a unique
trace-dual family (realised by `dualBasis B`), `tr(βγ) = D_B(β)·D_{B*}(γ)`, and for a self-dual
basis the coordinates are `D_B(η)ᵢ = tr(η ηᵢ)`. -/
theorem dual_basis_props {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) F) :
    (∃! Bs : Fin s → F, ∀ i j, tr F (B i * Bs j) = if i = j then 1 else 0) ∧
    (∀ i j, tr F (B i * dualBasis B j) = if i = j then 1 else 0) ∧
    (∀ β γ : F, tr F (β * γ) = DB B β ⬝ᵥ DB (dualBasis B) γ) ∧
    (IsSelfDual B → ∀ (η : F) (i : Fin s), DB B η i = tr F (η * B i)) := by sorry

end GaloisQudits.Review
