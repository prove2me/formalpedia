-- Prove2me | Theorems.hex_af.hex_9b.Thm_QNICNoGo_corollary_4_1
-- name    : QNICNoGo.corollary_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:27.159272+00:00
-- url     : https://prove2.me/theorems/af9bf678-d82c-5014-980c-615be68a34ac
-- title:
--   Corollary 4.1: randomness preservation with $(k,r)$ revealed
-- statement:
--   Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a QCA-secure SKQES and $\mathcal A$ an attack channel. With $\Gamma_R=\mathbb E_{k,r}[\mathrm{Reveal}_{k,r}\circ\mathrm{Dec}_k\circ\mathcal A\circ\mathrm{Enc}_{k;r}]$ (Definition 4.2), $\hat\Gamma_R=\mathbb E_{k,r}[\mathrm{Reveal}_{k,r}\circ\mathrm{Dec}_{k;r}\circ\mathcal A\circ\mathrm{Enc}_{k;r}]$ and their acceptance branches,
--   $$\|\Gamma_R^{acc}-\hat\Gamma_R^{acc}\|_\diamond\le\mathrm{negl}(n).$$
--
--   Differences from the source:
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
--   - reading: "≤ negl(n)" for a fixed attack A : CR → CR → for every family of attack channels A_n on C ⊗ R_n (R_n any finite register) there is a negligible ν (depending on the family) with the bound ≤ ν(n) for every n; reason: the security parameter n varies, so a fixed attack is a family A_n; this is how QCA security (Definition 2.7) is quantified
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Corollary 4.1, p. 16

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Corollary 4.1** (p. 16). If the SKQES is QCA secure, then for every attack channel `A`,
`‖Γ_R^acc − Γ̂_R^acc‖⋄ ≤ negl(n)`. -/
theorem corollary_4_1 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q)
    {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)) (hA : ∀ n, IsChannel (A n)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ n, dnorm (Q.GammaRAcc n (A n) - Q.GammaHatRAcc n (A n)) ≤ ν n := by sorry

end QNICNoGo
