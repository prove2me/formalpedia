-- Prove2me | Theorems.hex_50.hex_dc.Thm_QLSSimOpt_lemma_6_3
-- name    : QLSSimOpt.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:19.514963+00:00
-- url     : https://prove2.me/theorems/50dc1a57-6aa0-50c0-a356-89b20efef980
-- title:
--   Lemma 6.3 — cyclic history: ‖H_z‖ = 1, ‖H_z⁻¹‖ = κ, κ/2 ≤ Y ≤ κ independent of z, clock in 𝒯 w.p. ≥ λ^{2m}/256 holding the parity
-- statement:
--   For real $\kappa\ge4$, $m\ge1$ and $\lambda,\ell,L,H_z,b_{\rm hist}$ of Definition 6.2: for every $z\in\{0,1\}^m$, $\|H_z\|=1$, $H_z$ is invertible with $\|H_z^{-1}\|=\kappa$, and $Y=\|H_z^{-1}b_{\rm hist}\|$ satisfies $\kappa/2\le Y\le\kappa$; $Y$ is the same for all $z$; for $|\psi_z\rangle=H_z^{-1}|b_{\rm hist}\rangle/Y$, the probability that the clock register lies in $\mathcal T=\{\ell+m-1,\dots,2\ell+m-2\}$ is at least $\lambda^{2m}/256$ (45), and for every clock value in $\mathcal T$ the amplitude of $|\psi_z\rangle$ on the work-qubit value $\neg(z_1\oplus\cdots\oplus z_m)$ is zero (so conditioned on that clock value $W$ is $|z_1\oplus\cdots\oplus z_m\rangle$).
--
--   Differences from the source:
--   - encoding: clock K ≃ C^L, work qubit W, z ∈ {0,1}^m → `Fin L × Bool`, `z : Fin m → Bool` (z_{i+1} = z i), the gates V_j as flip bits; reason: change of coordinates
--   - encoding: "If register K is measured, the outcome lies in 𝒯 with probability at least λ^{2m}/256; conditioned on any clock outcome in 𝒯, W is |z₁ ⊕ ⋯ ⊕ z_m⟩" → the sum over j ∈ 𝒯 of the squared amplitudes of ψ_z is ≥ λ^{2m}/256, and ψ_z(j, ¬parity) = 0 for j ∈ 𝒯; reason: Born rule; the conditional state is the stated basis state exactly when the other amplitude vanishes
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 6.3, p. 26

import Mathlib
import Definitions.hex_33.hex_15.Def_QLSSimOpt_History

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 6.3, arXiv:2609.33686v1, p. 26. For real `κ ≥ 4`, `m ≥ 1` and `λ, ℓ, L, H_z, b_hist` of
Definition 6.2: for every `z ∈ {0,1}^m`, `‖H_z‖ = 1`, `H_z` is invertible with `‖H_z⁻¹‖ = κ`, and
`Y := ‖H_z⁻¹b_hist‖` satisfies `κ/2 ≤ Y ≤ κ`; `Y` does not depend on `z`; for the normalized history
solution `|ψ_z⟩ = H_z⁻¹|b_hist⟩/Y`, the clock register lies in `𝒯 = {ℓ + m − 1, …, 2ℓ + m − 2}` with
probability at least `λ^{2m}/256` (45), and for every clock value in `𝒯` the work qubit of `|ψ_z⟩` is
in the basis state `|z₁ ⊕ ⋯ ⊕ z_m⟩` (zero amplitude on the other value). -/
theorem lemma_6_3 (κ : ℝ) (m : ℕ) (hκ : 4 ≤ κ) (hm : 1 ≤ m) :
    (∀ z : Fin m → Bool,
      specNorm (histH κ m z) = 1 ∧ IsUnit (histH κ m z) ∧ specNorm (histH κ m z)⁻¹ = κ ∧
      κ / 2 ≤ ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ ∧ ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ ≤ κ) ∧
    (∀ z z' : Fin m → Bool,
      ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ = ‖act (histH κ m z')⁻¹ (histBvec κ m)‖) ∧
    ∀ z : Fin m → Bool,
      histLambda κ ^ (2 * m) / 256 ≤
        ∑ p : Fin (histL κ m) × Bool,
          (if histT (histEll κ) m p.1 then
            ‖normalizedVec (act (histH κ m z)⁻¹ (histBvec κ m)) p‖ ^ 2 else 0) ∧
      ∀ j : Fin (histL κ m), histT (histEll κ) m j →
        normalizedVec (act (histH κ m z)⁻¹ (histBvec κ m)) (j, !parity z) = 0 := by sorry

end QLSSimOpt
