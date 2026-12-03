-- Prove2me | Theorems.hex_a4.hex_97.Thm_CityCS_cs_cca
-- name    : CityCS.cs_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T20:30:30.892944+00:00
-- url     : https://prove2.me/theorems/a497cb47-a961-5671-a7f6-2cf08ae6b542
-- title:
--   Cramer–Shoup is IND-CCA2 secure
-- statement:
--   Let $|G|$ be prime and $g\ne1$. For every keyed hash $H$, budget $q_D$ and IND-CCA2 adversary $A$: $\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{CS}}(A)\le2\,\mathrm{Adv}^{\mathrm{ddh}}(\mathrm{csDDH}(A))+2\,\mathrm{Adv}^{\mathrm{tcr}}_H(\mathrm{csTCR}(A))+(8q_D+4)/|G|$.
-- source:
--   Cramer, Shoup, A Practical Public Key Cryptosystem Provably Secure against Adaptive Chosen Ciphertext Attack, CRYPTO 1998, https://eprint.iacr.org/1998/006

import Mathlib
import Definitions.hex_a2.hex_e4.Def_CityCS

namespace CityCS

/-- **Cramer–Shoup is IND-CCA2 secure** (Cramer–Shoup 1998). Let `|G|` be prime and
`g ≠ 1`. For every keyed hash `H`, decryption budget `qD` and IND-CCA2 adversary `A`
against `CS g HK H`,
`advCCA ≤ 2 · advDDH(g, csDDH A) + 2 · advTCR(H, csTCR A) + (8 qD + 4) / |G|`
for the fixed reductions `csDDH` and `csTCR`. -/
theorem cs_cca {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (HK : Type)
    [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (hG : (Fintype.card G).Prime) (hg : g ≠ 1) :
    advCCA (CS g HK H) qD A ≤
      2 * advDDH g (csDDH g HK H qD A) + 2 * advTCR H (csTCR g HK H qD A) +
        (8 * qD + 4) / Fintype.card G := by sorry

end CityCS
