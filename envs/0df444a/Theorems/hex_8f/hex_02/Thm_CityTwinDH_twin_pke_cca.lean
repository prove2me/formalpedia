-- Prove2me | Theorems.hex_8f.hex_02.Thm_CityTwinDH_twin_pke_cca
-- name    : CityTwinDH.twin_pke_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:14.269318+00:00
-- url     : https://prove2.me/theorems/8f02ea69-5354-5df7-b0ab-65e014dd84bb
-- title:
--   Twin ElGamal encryption is IND-CCA under CDH in the random-oracle model
-- statement:
--   Let $|G|=p$ be prime and $(E,D)$ a deterministic symmetric cipher with key space $K$. For the scheme $\mathrm{Enc}(m)=(Y,E_k(m))$, $k=H(Y,Y^{x_1},Y^{x_2})$, and every adversary $A$ with one left-or-right challenge, at most $q_h$ hash and $q_d$ decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{PKE}}(A)\le2\,\mathrm{Adv}^{\mathrm{dh}}\big(\mathsf{twinRed}_{q_h}(\mathsf{pkeRed}(A))\big)+\frac{2q_h}{p}+\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{SE}}(\mathsf{seRed}(A)).$$
--   Advantages are distinguishing advantages $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|$, twice those of the paper.
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, Theorem 4

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Twin ElGamal encryption is IND-CCA under CDH in the ROM** (Cash–Kiltz–Shoup,
Theorem 4). In a group of prime order `p`, for the scheme `enc(m) = (Y, E_k(m))`,
`k = H(Y, Y^x₁, Y^x₂)`, with a symmetric cipher `D = (E, D)`, every adversary `A` with at
most `qh` hash and `qd` decryption queries satisfies
`AdvCCA(A) ≤ 2·AdvDH(B_dh) + 2·qh/p + AdvCCA_SE(B_sym)` with the fixed reductions
`B_dh = twinRed (pkeRed A)` and `B_sym = seRed A` (advantages are distinguishing
advantages, i.e. twice those of the paper). -/
theorem twin_pke_cca (g : G) (hp : (Fintype.card G).Prime) {K : Type} [Fintype K]
    (D : SE K) (qh qd : ℕ) (A : OAdv (twinFam g).P (PQ (twinFam g) D) (PR G D) Bool) :
    advPKE (twinFam g) D g qh qd A ≤
      2 * advCDH g (twinRed g qh (pkeRed (twinFam g) D qh qd A)) +
        2 * (qh : ℝ) / (Fintype.card G : ℝ) +
        advSE D qd (seRed (twinFam g) D g qh qd A) := by
  sorry

end CityTwinDH
