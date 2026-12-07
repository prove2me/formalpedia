-- Prove2me | Theorems.hex_b6.hex_7b.Thm_QNICNoGo_lemma_4_4
-- name    : QNICNoGo.lemma_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:26.798811+00:00
-- url     : https://prove2.me/theorems/b67b4ad7-6ca2-59ac-92b6-941b6d1ce83f
-- title:
--   Lemma 4.4: QCA security implies retrospective security
-- statement:
--   If $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ is a SKQES with QCA security (Definition 2.7), then it is QCA with retrospective security (Definition 4.2): the real and simulated attack maps remain negligibly close when the key and encryption randomness $(k,r)$ are revealed upon successful decryption.
--
--   Differences from the source:
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 4.4, p. 16

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 4.4** (p. 16). A SKQES with QCA security has retrospective security. -/
theorem lemma_4_4 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q) : RetroSecure Q := by sorry

end QNICNoGo
