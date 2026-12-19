-- Prove2me | Theorems.hex_c4.hex_b2.Thm_GMProbEnc_signed_output_tests
-- name    : GMProbEnc.signed_output_tests
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T09:03:11.358834+00:00
-- url     : https://prove2.me/theorems/c4b24533-0956-521d-9798-f7c14034d7b8
-- title:
--   Signed one-bit representation of output equality on supported inputs
-- statement:
--   For a polynomial-size circuit on supported public-key and ciphertext inputs, represent every output equality indicator as a signed average of one-bit tests of polynomial gate count. The probability weights and tests are common to all supported inputs and target strings v. Only the coefficients in [-1,1] may depend on v. The family may be exponentially large. The intended construction uses parity characters on distinct live output wires, discarding repetitions and input wires that always read padding. There is no security hypothesis.
-- source:
--   Derived circuit lemma for GMProbEnc.theorem_5_2 (Goldwasser and Micali, Probabilistic Encryption, JCSS 28, 1984, p. 287). Proposed proof via orthogonality of Boolean parity characters.

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

open Classical in
theorem signed_output_tests (Pk : PKC) (MG : MsgGen)
    (hg : Pk.gen.IsExpPoly) (he : Pk.enc.IsExpPoly) (hm : MG.IsMG) (R : ℕ[X]) :
    ∃ B : ℕ[X], ∀ k : ℕ, ∀ C : AnyCircuit, C.size ≤ R.eval k →
      ∃ (r : ℕ) (T : Fin r → LineTapper) (w : Fin r → ℝ)
        (s : List Bool → Fin r → ℝ),
        (∀ i, (T i).2.size ≤ B.eval k) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ v i, |s v i| ≤ 1) ∧
        ∀ e ∈ (Pk.keyLaw k).support, ∀ m ∈ (MG.law k).support,
          ∀ α ∈ (Pk.encLaw e m).support, ∀ v : List Bool,
          (if C.2.2.evalStr (advInput e α) = v then (1:ℝ) else 0) =
            ∑ i, w i * (s v i * (if (T i).2.bit (advInput e α) = true then 1 else -1)) := by sorry

end GMProbEnc
