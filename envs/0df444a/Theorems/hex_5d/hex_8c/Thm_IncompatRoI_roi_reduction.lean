-- Prove2me | Theorems.hex_5d.hex_8c.Thm_IncompatRoI_roi_reduction
-- name    : IncompatRoI.roi_reduction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:12.688551+00:00
-- url     : https://prove2.me/theorems/5d8c7775-41f4-539a-9b0b-dd375d65b08e
-- title:
--   Section 3 — $R(\Lambda,E)=R(\Lambda,\Gamma^E)$ and $R(E,F)=R(\Gamma^E,\Gamma^F)$
-- statement:
--   Let $\Lambda\in\mathcal C(A\to B)$ be a channel and $E^X$, $F^Y$ POVMs on $A$, with measurement channels $\Gamma^E(\rho)=\sum_x\mathrm{Tr}[E^x\rho]|x\rangle\langle x|$ and $\Gamma^F$. Then
--   $$R(\Lambda,E^X)=R(\Lambda,\Gamma^{E}),\qquad R(E^X,F^Y)=R(\Gamma^{E},\Gamma^{F}),$$
--   where the left-hand sides are the RoIs (1) and (2) and the right-hand sides the RoI of Definition 2 of a pair of channels.
--
--   This reduces every robustness involving POVMs to the channel case, so Theorem 1 applies to measurements.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: E-channel: an instrument with I^{x†}(1_B) = E^x → `ChannelPOVMCompatible`: CP maps I^x with Σ_x I^x = Λ, Σ_x I^x trace preserving, and Tr I^x(ρ) = Tr[E^x ρ] for all ρ; reason: equivalent by the definition of the Hilbert–Schmidt adjoint, E^x being Hermitian
--   - encoding: R defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - encoding: the channel pair (Λ, Γ^E) → the `Fin 2`-indexed family `pairFam Λ (measChannel E)` with output systems `![B, X]`; reason: a pair is a family of two channels
-- source:
--   arXiv:2605.11924v3, Section 3, reduction of the RoI to measurement channels, p. 4

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Section 3, reduction of the RoI to measurement channels**, p. 4.
`R(Λ_{A→B}, E^X_A) = R(Λ_{A→B}, Γ^{E}_A)` and `R(E^X_A, F^Y_A) = R(Γ^{E}_A, Γ^{F}_A)`: the RoIs (1),
(2) equal the channel-pair RoI of Definition 2 with the measurement channels. -/
theorem roi_reduction {A B X Y : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F) :
    RoIChannelPOVM Λ E = RoI (pairFam Λ (measChannel E)) ∧
      RoIPOVM E F = RoI (pairFam (measChannel E) (measChannel F)) := by sorry

end IncompatRoI
