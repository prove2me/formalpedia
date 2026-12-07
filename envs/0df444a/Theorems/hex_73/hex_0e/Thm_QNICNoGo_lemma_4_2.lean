-- Prove2me | Theorems.hex_73.hex_0e.Thm_QNICNoGo_lemma_4_2
-- name    : QNICNoGo.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:20.976216+00:00
-- url     : https://prove2.me/theorems/730e5cea-eb34-5636-a5d1-f56e84e451ac
-- title:
--   Lemma 4.2: randomness preservation, $\|\Gamma^{acc}-\hat\Gamma^{acc}\|_\diamond\le\mathrm{negl}(n)$
-- statement:
--   Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a QCA-secure SKQES and $\mathcal A:L(C\otimes R)\to L(C\otimes R)$ an attack channel with real effective attack map $\Gamma=\mathbb E_k[\mathrm{Dec}_k\circ\mathcal A\circ\mathrm{Enc}_k]$ and acceptance branch $\Gamma^{acc}$. Let $\hat\Gamma=\mathbb E_{k,r}[\mathrm{Dec}_{k;r}\circ\mathcal A\circ\mathrm{Enc}_{k;r}]$, where $\mathrm{Dec}_{k;r}$ accepts only ciphertexts encrypted with randomness $r$, with acceptance branch $\hat\Gamma^{acc}$. Then
--   $$\|\Gamma^{acc}-\hat\Gamma^{acc}\|_\diamond\le\mathrm{negl}(n).$$
--   An attacker cannot move a valid ciphertext to one encrypted with different randomness.
--
--   Differences from the source:
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
--   - reading: "≤ negl(n)" for a fixed attack A : CR → CR → for every family of attack channels A_n on C ⊗ R_n (R_n any finite register) there is a negligible ν (depending on the family) with the bound ≤ ν(n) for every n; reason: the security parameter n varies, so a fixed attack is a family A_n; this is how QCA security (Definition 2.7) is quantified
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 4.2, p. 13

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 4.2** (randomness preservation, pp. 13–14). If the SKQES is QCA secure, then for every
attack channel `A : L(C ⊗ R) → L(C ⊗ R)`, `‖Γ^acc − Γ̂^acc‖⋄ ≤ negl(n)`. -/
theorem lemma_4_2 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q)
    {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)) (hA : ∀ n, IsChannel (A n)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ n, dnorm (Q.GammaAcc n (A n) - Q.GammaHatAcc n (A n)) ≤ ν n := by sorry

end QNICNoGo
