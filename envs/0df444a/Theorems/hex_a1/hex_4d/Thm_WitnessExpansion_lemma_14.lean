-- Prove2me | Theorems.hex_a1.hex_4d.Thm_WitnessExpansion_lemma_14
-- name    : WitnessExpansion.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:53.514969+00:00
-- url     : https://prove2.me/theorems/a14db60a-0b50-5675-b29b-58fb4f6a53b3
-- title:
--   Lemma 14 — $S_r(\psi)\ge0$
-- statement:
--   For $n\ge4$, every fixed-parity pure state $\psi$ and every $0\le r\le2n$: $S_r(\psi)=\sum_{\ell=0}^n(-1)^\ell K_r(2\ell;2n)B_\ell(\psi)\ge0$ (F137), with the binary Krawtchouk polynomial $K_r(t;2n)=\sum_{j=0}^r(-1)^j\binom tj\binom{2n-t}{r-j}$ (F135).
--
--   Differences from the source:
--   - reading: n-qubit fermionic system → n ≥ 4; reason: standing assumption of Section VII B (p. 13): ‘we assume n ≥ 4 in the following text’, used for Sections VII B-C and Appendix F 2-3
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: fixed-parity pure state ψ → IsFixedParityPure n ψ: ψ = |ψ⟩⟨ψ| for a unit vector and ψ Z^{⊗n} = Z^{⊗n} ψ; reason: same objects (p. 14, (F104))
-- source:
--   arXiv:2606.27105v1, Lemma 14, p. 69

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 14** (`S_r(ψ)` is nonnegative), arXiv:2606.27105v1, p. 69. For `n ≥ 4`, every
fixed-parity pure state `ψ` and every `0 ≤ r ≤ 2n`,
`S_r(ψ) = Σ_{ℓ=0}^n (−1)^ℓ K_r(2ℓ; 2n) B_ℓ(ψ) ≥ 0` (F137), `K_r` the binary Krawtchouk polynomial
(F135). -/
theorem lemma_14 (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) (r : ℕ)
    (hr : r ≤ 2 * n) : 0 ≤ sFun n r ψ := by sorry

end WitnessExpansion
