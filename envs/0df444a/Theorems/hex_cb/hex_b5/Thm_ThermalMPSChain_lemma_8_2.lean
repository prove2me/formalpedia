-- Prove2me | Theorems.hex_cb.hex_b5.Thm_ThermalMPSChain_lemma_8_2
-- name    : ThermalMPSChain.lemma_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:35.681372+00:00
-- url     : https://prove2.me/theorems/cbb5a8a0-2ec5-53a3-96ea-0b168def5d11
-- title:
--   Lemma 8.2 — Araki expansional e^{−βH}e^{β(H−H₁)} = I + Σ_t β^t/t! Σ_ℓ E_{t,ℓ}, supp E_{t,ℓ} ⊆ [ℓ], ‖E_{t,ℓ}‖ ≤ 2^t P_{t,ℓ}
-- statement:
--   Let $H$ be a geometrically $K$-local Hamiltonian on $n\ge1$ qubits, $H_1$ the terms that contain the first site, and $\beta\ge1/2$. Then
--   $$e^{-\beta H}e^{\beta(H-H_1)}=I+\sum_{t=1}^\infty\frac{\beta^t}{t!}\sum_{\ell=0}^nE_{t,\ell},$$
--   where each $E_{t,\ell}$ is supported on $[\ell]$ and $\|E_{t,\ell}\|\le2^tP^{(K)}_{t,\ell}$. The $E_{t,\ell}$ are those of the proof: $E_{t,\ell}=\sum(-1)^tW_{j_t}\circ\cdots\circ W_{j_1}(I)$ over the valid growth sets with union $[\ell]$, $W_1(Y)=H_1Y$, $W_j(Y)=[H_j,Y]$.
--
--   Differences from the source:
--   - generalization: there exist E_{t,ℓ} with the decomposition and bounds → the explicit E_{t,ℓ} of the proof (`arakiTerm`) satisfy them; reason: a witness for the existential statement; it specializes to the source and is the object Lemmas 8.4, 8.6 and 9.1 build on
--   - encoding: the series Σ_{t=1}^∞ → HasSum over t ≥ 1 (index shifted by one); reason: Lean's notion of a convergent series; same statement
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 8.2, p. 20 (PDF p. 22)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 8.2 (Locality of the Araki expansional).** arXiv:2602.13386v2, Lemma 8.2, p. 20.

For a geometrically `K`-local Hamiltonian `H` on `n ≥ 1` qubits, `H₁` the terms that contain the
first site, and `β ≥ 1/2`:
`e^{-βH} e^{β(H-H₁)} = I + ∑_{t=1}^∞ (β^t/t!) ∑_{ℓ=0}^n E_{t,ℓ}`, where each `E_{t,ℓ}` is supported
on `[ℓ]` and `‖E_{t,ℓ}‖ ≤ 2^t P^{(K)}_{t,ℓ}`.

**Formalization Note.** Stated for the explicit `E_{t,ℓ}` of the proof (`arakiTerm`: the sum over
the valid growth sets with union `[ℓ]` of the unrolled recurrence), which implies the existential
statement. The series over `t ≥ 1` is a `HasSum` (index `t` is the paper's `t + 1`). -/
theorem lemma_8_2 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) :
    (∀ t, 1 ≤ t → ∀ ℓ ≤ n,
      IsSupportedOn (H.arakiTerm t ℓ) (prefixSet n ℓ) ∧
        opNorm (H.arakiTerm t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ)) ∧
    HasSum (fun t : ℕ => (β ^ (t + 1) / ((t + 1)! : ℝ)) •
        ∑ ℓ ∈ Finset.range (n + 1), H.arakiTerm (t + 1) ℓ)
      (H.araki β - 1) := by sorry

end ThermalMPSChain
