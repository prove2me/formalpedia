-- Prove2me | Theorems.hex_b1.hex_32.Thm_IncompatRoI_proposition_5
-- name    : IncompatRoI.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:08.042746+00:00
-- url     : https://prove2.me/theorems/b1328918-4fe6-55fd-8edc-fff66f71f967
-- title:
--   Proposition 5 — Choi characterization of channel–POVM compatibility
-- statement:
--   Let $\Lambda\in\mathcal C(A\to B)$ be a channel and $E^X$ a POVM on $A$. The pair $(\Lambda,E^X)$ is compatible if and only if there are operators $\{C^x_{BR}\}_{x\in X}$ ($R\simeq A$) with
--   $$\sum_{x\in X}C^x_{BR}=C_{BR}(\Lambda),\qquad \mathrm{Tr}_B\,C^x_{BR}=E^{x\top}\ (\forall x),\qquad C^x_{BR}\succeq0\ (\forall x),$$
--   where $C_{BR}(\Lambda)$ is the unnormalized Choi operator and the transpose is taken in the standard basis.
--
--   This turns compatibility of a channel with a POVM into semidefinite constraints, from which the SDPs of Appendix A.2 follow.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: E-channel: an instrument with I^{x†}(1_B) = E^x → `ChannelPOVMCompatible`: CP maps I^x with Σ_x I^x = Λ, Σ_x I^x trace preserving, and Tr I^x(ρ) = Tr[E^x ρ] for all ρ; reason: equivalent by the definition of the Hilbert–Schmidt adjoint, E^x being Hermitian
-- source:
--   arXiv:2605.11924v3, Proposition 5, p. 18

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Proposition 5**, p. 18. A channel-POVM pair `(Λ_{A→B}, E^X_A)` is
compatible iff there are operators `C^x_{BR} ⪰ 0` (`R ≃ A`) with `Σ_x C^x_{BR} = C_{BR}(Λ)` and
`Tr_B C^x_{BR} = (E^x)^⊤` for every `x`. -/
theorem proposition_5 {A B X : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype X]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    ChannelPOVMCompatible Λ E ↔
      ∃ C : X → Matrix (B × A) (B × A) ℂ,
        (∑ x, C x = choi Λ) ∧ (∀ x, ptraceLeft (C x) = (E x)ᵀ) ∧ ∀ x, (C x).PosSemidef := by sorry

end IncompatRoI
