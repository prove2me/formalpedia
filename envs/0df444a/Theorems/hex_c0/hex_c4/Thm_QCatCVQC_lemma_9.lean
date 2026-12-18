-- Prove2me | Theorems.hex_c0.hex_c4.Thm_QCatCVQC_lemma_9
-- name    : QCatCVQC.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:00.794639+00:00
-- url     : https://prove2.me/theorems/c0c41638-7ce7-5e58-9dd3-46cd8648ebb3
-- title:
--   Lemma 9 — X/Z-only Kitaev Hamiltonian
-- statement:
--   The unary-clock Kitaev Hamiltonian $H_{\tilde V}$ of the compiled circuit is a real linear combination of tensor products of Pauli $I$, $X$ and $Z$.
--
--   Differences from the source:
--   - encoding: gates of the complex verifier → CNOT gates have distinct control and target (CGate.Valid); reason: well-formedness of a circuit
--   - encoding: the unary-clock Kitaev Hamiltonian [KSV02] → H_clock + H_in + H_out + H_prop with unit weights as in QCatCVQC.RealEnc_Defs (clean ancillas checked at time 0, encoding ancilla unrestricted); reason: the paper does not fix weights; the I/X/Z support does not depend on them
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 72 (PDF 75), Lemma 9

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 9 (X/Z-only Kitaev Hamiltonian)** (arXiv:2602.09282v2, p. 72, PDF 75). The unary-clock
Kitaev Hamiltonian `H_{\tilde V}` of the compiled circuit is a real linear combination of tensor products
of Pauli `I`, `X` and `Z` operators. -/
theorem lemma_9 (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (h0 : 0 < n + k) :
    InRealIXZSpan (kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0) := by sorry

end QCatCVQC
