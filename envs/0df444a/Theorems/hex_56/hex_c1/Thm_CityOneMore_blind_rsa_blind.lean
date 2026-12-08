-- Prove2me | Theorems.hex_56.hex_c1.Thm_CityOneMore_blind_rsa_blind
-- name    : CityOneMore.blind_rsa_blind
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:20.871114+00:00
-- url     : https://prove2.me/theorems/56c13fb0-222e-5a21-acc6-41d9e55ba86e
-- title:
--   Perfect blindness of Chaum's blind signature
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$ and $h_0,h_1\in G$ the hash values of two messages. A malicious signer $S$ (unbounded, with finite coins) plays the blindness game: a uniform bit $b$ and uniform $r_0,r_1\in G$ are drawn; session 1 blinds $h_b$ as $h_b\cdot f(r_0)$ and session 2 blinds $h_{1-b}$ as $h_{1-b}\cdot f(r_1)$; $S$ sees both blinded messages and returns two replies; the replies are unblinded, and if both resulting signatures verify $S$ receives them ordered by message ($\sigma(m_0),\sigma(m_1)$), otherwise $\bot$; finally $S$ outputs a guess for $b$. For every such $S$,
--   $$\Pr[S\text{ guesses }b]=\tfrac12\quad\text{exactly.}$$
-- source:
--   D. Chaum, Blind Signatures for Untraceable Payments, CRYPTO 1982, https://doi.org/10.1007/978-1-4757-0602-4_18 (unconditional blindness); game in the style of Juels–Luby–Ostrovsky, see also M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **Perfect blindness of Chaum's blind signature (Chaum 1982; BNPS).** For every
public automorphism `f`, all hash values `h0`, `h1` of the two messages and every (unbounded,
malicious, concurrent) signer `S`, the signer guesses which session carried which message
with probability exactly `1/2`, even after seeing the unblinded signatures. -/
theorem blind_rsa_blind {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (f : G ≃* G) (h0 h1 : G) (S : Signer G) :
    prob (blindWins f h0 h1 S) = 1 / 2 := by
  sorry
end CityOneMore
