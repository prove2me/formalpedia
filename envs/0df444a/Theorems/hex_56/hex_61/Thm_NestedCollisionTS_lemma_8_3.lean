-- Prove2me | Theorems.hex_56.hex_61.Thm_NestedCollisionTS_lemma_8_3
-- name    : NestedCollisionTS.lemma_8_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:10.36067+00:00
-- url     : https://prove2.me/theorems/56612dd8-07ea-5040-9e5d-7357be87a50a
-- title:
--   Lemma 8.3 — advice removal: P^{(1)}_{FlipTest} ≤ 2 (P^{uniform,(S)}_{FlipTest})^{1/(2S−1)}
-- statement:
--   **Lemma 8.3** (arXiv:2602.23763v3, p. 41). With $P^{\mathsf{uniform},(k)}_{\mathsf{FlipTest}}=\mathrm{Tr}\big((\Pi_{\mathsf{FlipTest}}\Pi_{\mathsf{reset}})^k\rho_{\mathsf{standard}}(\Pi_{\mathsf{reset}}\Pi_{\mathsf{FlipTest}})^k\big)$,
--   $$P^{(1)}_{\mathsf{FlipTest}}\le2\big(P^{\mathsf{uniform},(S)}_{\mathsf{FlipTest}}\big)^{1/(2S-1)},$$
--   where $S\ge1$ is the number of qubits of the advice register ($|Q|=2^S$).
--
--   Differences from the source:
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: S-qubit advice register XUW → a register Q with Fintype.card Q = 2^S, S ≥ 1; reason: ρ_mixed = I/2^S (p. 38); S ≥ 1 makes 2S − 1 positive
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.3, p. 41

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.3** (arXiv:2602.23763v3, p. 41). Let
`P^{uniform,(k)}_{FlipTest} = Tr((Π^{𝒜',{y_H}}_{FlipTest} Π_reset)^k ρ_standard (Π_reset Π^{𝒜',{y_H}}_{FlipTest})^k)`.
Then `P^{(1)}_{FlipTest} ≤ 2 (P^{uniform,(S)}_{FlipTest})^{1/(2S-1)}`, where `S ≥ 1` is the number of
qubits of the advice register `XUW` (`|Q| = 2^S`). -/
theorem lemma_8_3 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (adv : DStd M n → OutReg M l 1 → Q → ℂ) (hadv : IsAdvice adv)
    (S : ℕ) (hS : 1 ≤ S) (hQ : Fintype.card Q = 2 ^ S) :
    pFlip A' yH adv 1 ≤ 2 * (pUniform A' yH S) ^ ((1 : ℝ) / (2 * (S : ℝ) - 1)) := by sorry

end NestedCollisionTS
