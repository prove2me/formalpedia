-- Prove2me | Theorems.hex_94.hex_c0.Thm_CityCS_cs_rand
-- name    : CityCS.cs_rand
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T20:30:29.35914+00:00
-- url     : https://prove2.me/theorems/94c04670-3079-51f6-a8c5-0dfb52f0a9cb
-- title:
--   Cramer–Shoup: random-tuple step
-- statement:
--   Let $|G|$ be prime and $g\ne1$. For every budget $q_D$ and IND-CCA2 adversary $A$: on a uniform tuple $(g^w,g^r,g^t)$, the DDH simulation's output probabilities for $b=0$ and $b=1$ differ by at most $2\,\mathrm{Adv}^{\mathrm{tcr}}_H(\mathrm{csTCR}(A))+(4q_D+4)/|G|$.
-- source:
--   Cramer, Shoup, A Practical Public Key Cryptosystem Provably Secure against Adaptive Chosen Ciphertext Attack, CRYPTO 1998, https://eprint.iacr.org/1998/006

import Mathlib
import Definitions.hex_a2.hex_e4.Def_CityCS

namespace CityCS

/-- **Random-tuple step.** Let `|G|` be prime and `g ≠ 1`. For every decryption budget `qD`
and IND-CCA2 adversary `A` against `CS g HK H`, the DDH simulation `ddhSimOut` on a
uniform tuple `(g^w, g^r, g^t)` outputs `1` with probabilities for `b = 0` and `b = 1` that
differ by at most `2 · advTCR(H, csTCR A) + (4 qD + 4) / |G|`. -/
theorem cs_rand {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (HK : Type)
    [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (hG : (Fintype.card G).Prime) (hg : g ≠ 1) :
    |prob (fun p : (A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK) × Zq G × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 false (pw g p.2.1) (pw g p.2.2.1) (pw g p.2.2.2) = true) -
      prob (fun p : (A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK) × Zq G × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 true (pw g p.2.1) (pw g p.2.2.1) (pw g p.2.2.2) = true)|
      ≤ 2 * advTCR H (csTCR g HK H qD A) + (4 * qD + 4) / Fintype.card G := by sorry

end CityCS
