-- Prove2me | Theorems.hex_94.hex_86.Thm_QNICNoGo_lemma_4_1
-- name    : QNICNoGo.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:15.013193+00:00
-- url     : https://prove2.me/theorems/94867bd3-d46f-5f4a-ab86-46e6941dd684
-- title:
--   Lemma 4.1: deferral lemma, $\|\mathrm{Exp}_{real}-\mathrm{Exp}_{defer}\|_\diamond\le\mathrm{negl}(n)$
-- statement:
--   Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a SKQES with QCA security and $\mathcal A:L(C\otimes R)\to L(C\otimes R)$ a quantum channel. Then
--   $$\|\mathrm{Exp}^{\mathcal A}_{real}-\mathrm{Exp}^{\mathcal A}_{defer}\|_\diamond\le\mathrm{negl}(n).$$
--   A man-in-the-middle cannot tell whether the encrypted message was fixed before its attack or chosen afterwards and encrypted with the same key and randomness; this lets the attack of Section 5 defer the prover's first message.
--
--   Differences from the source:
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
--   - reading: "≤ negl(n)" for a fixed attack A : CR → CR → for every family of attack channels A_n on C ⊗ R_n (R_n any finite register) there is a negligible ν (depending on the family) with the bound ≤ ν(n) for every n; reason: the security parameter n varies, so a fixed attack is a family A_n; this is how QCA security (Definition 2.7) is quantified
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 4.1, p. 13

import Definitions.hex_14.hex_1c.Def_QNICNoGo_Experiments

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 4.1** (deferral lemma, p. 13). Let `(Gen, Enc, Dec)` be a SKQES with QCA security and
`A : L(C ⊗ R) → L(C ⊗ R)` a quantum channel. Then `‖Exp^A_real − Exp^A_defer‖⋄ ≤ negl(n)`. -/
theorem lemma_4_1 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q)
    {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)) (hA : ∀ n, IsChannel (A n)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ n, dnorm (Q.expReal n (A n) - Q.expDefer n (A n)) ≤ ν n := by sorry

end QNICNoGo
