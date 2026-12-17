-- Prove2me | Theorems.hex_c7.hex_57.Thm_SFHeisGap_theorem_1_tight
-- name    : SFHeisGap.theorem_1_tight
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:32.245634+00:00
-- url     : https://prove2.me/theorems/c757b172-7dae-50df-8c7c-bc3dd1d82301
-- title:
--   Tightness of Eq. (4) — $H=-\mu\sum_iZ_i$ is Suzuki-Fisher with smallest Z-field $\mu$ and $E_2-E_1=2\mu$
-- statement:
--   For every $n\ge1$ and $\mu\ge0$, the pure Z-field Hamiltonian $H=-\mu\sum_{i\in V}Z_i$ is a Suzuki-Fisher Hamiltonian, given by Suzuki-Fisher data whose Z-fields all equal $\mu$ (so its smallest Z-field is $\mu$), and it saturates Eq. (4): $E_2-E_1=2\mu$, with $E_1\le E_2$ its two smallest eigenvalues counted with multiplicity.
--
--   Differences from the source:
--   - encoding: saturated for a pure Z-field Hamiltonian, e.g. H = −µ Σ_{i∈V} Z_i → the example stated for every n ≥ 1 and µ ≥ 0, with H ∈ SF(n) witnessed by data with all µ^z_i = µ; reason: µ ≥ 0 is needed for H ∈ SF(n) (Definition 1) and n ≥ 1 for E_2 to exist; the paper's 'e.g.' names this family
--   - encoding: E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}, the eigenvalues of H → eigE H k: the k-th entry of the roots of the characteristic polynomial (with multiplicity, real parts) sorted increasingly; reason: H is Hermitian, so its characteristic roots are real and counted with multiplicity; same values
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Tightness of Eq. (4) (pure Z-field Hamiltonian), p. 2

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Tightness of Eq. (4)** (arXiv:2607.14401v1, p. 2). For every `n ≥ 1` and `µ ≥ 0`, the pure
Z-field Hamiltonian `H = −µ ∑_{i ∈ V} Z_i` is a Suzuki-Fisher Hamiltonian whose Z-fields all equal
`µ` (so its smallest Z-field is `µ`), and it saturates Eq. (4): `E_2 − E_1 = 2µ`. -/
theorem theorem_1_tight {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (hμ : 0 ≤ μ) :
    (∃ D : HeisData n, D.IsSF ∧ D.ham = -((μ : ℂ) • sumZ n) ∧ ∀ i, D.μz i = μ) ∧
      eigE (-((μ : ℂ) • sumZ n)) 2 - eigE (-((μ : ℂ) • sumZ n)) 1 = 2 * μ := by sorry

end SFHeisGap
