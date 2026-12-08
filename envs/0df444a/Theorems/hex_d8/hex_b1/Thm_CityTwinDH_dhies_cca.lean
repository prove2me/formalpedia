-- Prove2me | Theorems.hex_d8.hex_b1.Thm_CityTwinDH_dhies_cca
-- name    : CityTwinDH.dhies_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:16.030236+00:00
-- url     : https://prove2.me/theorems/d8b10f38-11dc-557e-9431-aa8ffc751e31
-- title:
--   DHIES-style hashed ElGamal encryption is IND-CCA under strong DH in the random-oracle model
-- statement:
--   Let $(E,D)$ be a deterministic symmetric cipher with key space $K$. For the scheme $\mathrm{Enc}(m)=(Y,E_k(m))$, $k=H(Y,Y^{x})$, in any finite commutative group, and every adversary $A$ with one left-or-right challenge, at most $q_h$ hash and $q_d$ decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{PKE}}(A)\le2\,\mathrm{Adv}^{\mathrm{sdh}}_{q_h}(\mathsf{pkeRed}(A))+\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{SE}}(\mathsf{seRed}(A)).$$
-- source:
--   M. Abdalla, M. Bellare, P. Rogaway, The Oracle Diffie-Hellman Assumptions and an Analysis of DHIES, CT-RSA 2001 (full version: https://cseweb.ucsd.edu/~mihir/papers/dhies.pdf), Theorems 2 and 6 of the full version; R. Cramer, V. Shoup, Design and Analysis of Practical Public-Key Encryption Schemes Secure against Adaptive Chosen Ciphertext Attack, SIAM J. Comput. 33(1), 2003, https://eprint.iacr.org/2001/108, §7.3 and §10.4; D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, §1.1

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **DHIES-style hashed ElGamal encryption is IND-CCA under strong DH in the ROM**
(Abdalla–Bellare–Rogaway 2001; Cramer–Shoup 2003, §7.3 and §10.4; Cash–Kiltz–Shoup §1.1). For the
scheme `enc(m) = (Y, E_k(m))`, `k = H(Y, Y^x)`, with a symmetric cipher `D = (E, D)`, every
adversary `A` with at most `qh` hash and `qd` decryption queries satisfies
`AdvCCA(A) ≤ 2·AdvSDH(pkeRed A) + AdvCCA_SE(seRed A)`, where `pkeRed A` makes at most `qh`
decision queries and `seRed A` at most `qd` decryption queries. -/
theorem dhies_cca (g : G) {K : Type} [Fintype K] (D : SE K) (qh qd : ℕ)
    (A : OAdv (hegFam g).P (PQ (hegFam g) D) (PR G D) Bool) :
    advPKE (hegFam g) D g qh qd A ≤
      2 * advStrong g (hegFam g) qh (pkeRed (hegFam g) D qh qd A) +
        advSE D qd (seRed (hegFam g) D g qh qd A) := by
  sorry

end CityTwinDH
