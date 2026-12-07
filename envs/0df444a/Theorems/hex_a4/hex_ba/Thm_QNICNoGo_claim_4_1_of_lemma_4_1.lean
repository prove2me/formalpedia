-- Prove2me | Theorems.hex_a4.hex_ba.Thm_QNICNoGo_claim_4_1_of_lemma_4_1
-- name    : QNICNoGo.claim_4_1_of_lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:15.431682+00:00
-- url     : https://prove2.me/theorems/a4ba0629-108e-5024-8666-0c70f7c9e646
-- title:
--   Claim 4.1 (proof of Lemma 4.1): $\|\mathrm{Exp}_{defer}-\mathrm{Hyb}_1\|_\diamond\le\mathrm{negl}(n)$
-- statement:
--   Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a QCA-secure SKQES and $\mathcal A:L(C\otimes R)\to L(C\otimes R)$ an attack channel, with the experiments of Figure 6 and the hybrids $\mathrm{Hyb}_1$, $\mathrm{Hyb}_2$ of the proof of Lemma 4.1. Then
--   $$\|\mathrm{Exp}^{\mathcal A}_{defer}-\mathrm{Hyb}_1\|_\diamond\le\mathrm{negl}(n).$$
--   This is one step of the hybrid argument for the deferral lemma.
--
--   Differences from the source:
--   - reading: an SKQES (Gen, Enc, Dec) → an SKQES given by its canonical-form data (Lemma 2.2): Gen, p_k, U_k, orthonormal tags, with invalid ciphertexts decrypted to ⊥ (R_k(ϱ) = Tr[ϱ]|⊥⟩⟨⊥|, the correction recorded on Fact 2.3); reason: every SKQES has this form by Lemma 2.2 ([AGM18], quoted); Sections 4–5 use the scheme only through it, and their arguments (Fact 2.3, Γ^rej, the verifier V_k of p. 21) use that invalid ciphertexts decrypt to ⊥
--   - reading: "≤ negl(n)" for a fixed attack A : CR → CR → for every family of attack channels A_n on C ⊗ R_n (R_n any finite register) there is a negligible ν (depending on the family) with the bound ≤ ν(n) for every n; reason: the security parameter n varies, so a fixed attack is a family A_n; this is how QCA security (Definition 2.7) is quantified
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Claim 4.1 (proof of Lemma 4.1), p. 18

import Definitions.hex_14.hex_1c.Def_QNICNoGo_Experiments

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Claim 4.1** (proof of Lemma 4.1, p. 18). For a QCA-secure SKQES and every attack channel `A`,
`‖Exp^A_defer − Hyb₁‖⋄ ≤ negl(n)`. -/
theorem claim_4_1_of_lemma_4_1 {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q)
    {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)) (hA : ∀ n, IsChannel (A n)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ n, dnorm (Q.expDefer n (A n) - Q.hybDefer1 n (A n)) ≤ ν n := by sorry

end QNICNoGo
