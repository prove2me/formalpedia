-- Prove2me | Theorems.hex_9b.hex_51.Thm_CitySE_ae_from_prfs
-- name    : CitySE.ae_from_prfs
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:09.775918+00:00
-- url     : https://prove2.me/theorems/9b51e172-f323-5a58-aedc-c3076bad7ab1
-- title:
--   Authenticated encryption from two PRFs (Encrypt-then-MAC with counter mode and a PRF-MAC)
-- statement:
--   Let $F:\mathbb{Z}_N\to R$ and $G:\mathbb{Z}_N\times R^\ell\to T$ be function families, $R$ a finite additive group, $T$ finite, $\ell\le N$. For all budgets $q_E,q_D$ and every IND-CCA adversary $A$ against Encrypt-then-MAC built from randomized counter mode under $F$ and the PRF-MAC under $G$,
--   $$\mathrm{Adv}^{\mathrm{cca}}(A)\le \mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{ctrRed}(B,0))+\mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{ctrRed}(B,1))+\frac{q_E(q_E-1)(2\ell-1)}{2N}+2q_D\Bigl(\mathrm{Adv}^{\mathrm{prf}}_G(\mathrm{macRed}(C))+\frac{1}{|T|}\Bigr),$$
--   where $B=\mathrm{cpaRed}(\mathrm{cpaOfCca}(A))$ and $C=\mathrm{intRed}(\mathrm{intOfCca}(A))$ are the fixed reductions of `CityEtM`.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025; Bellare, Desai, Jokipii, Rogaway, A Concrete Security Treatment of Symmetric Encryption, FOCS 1997, https://cseweb.ucsd.edu/~mihir/papers/sym-enc.html (randomized counter mode, "CTR$"); Bellare, Kilian, Rogaway, The Security of the Cipher Block Chaining Message Authentication Code, CRYPTO 1994 / JCSS 2000, https://cseweb.ucsd.edu/~mihir/papers/cbc.html (a PRF is a secure MAC); also Goldreich, Goldwasser, Micali 1986

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **Authenticated encryption from two PRFs.** Encrypt-then-MAC with randomized counter
mode under `F : ZMod N → R` (`ℓ ≤ N`) and the PRF-MAC under `G` on ciphertexts is IND-CCA
secure: for all budgets `qE`, `qD` and every IND-CCA adversary `A`, with
`B = cpaRed (cpaOfCca A)` and `C = intRed (intOfCca A)` the fixed reductions of `CityEtM`,
`advCCA ≤ advPRF(F, ctrRed B false) + advPRF(F, ctrRed B true) + qE(qE-1)(2ℓ-1)/(2N)
  + 2 qD (advPRF(G, macRed C) + 1/|T|)`. -/
theorem ae_from_prfs (N ℓ qE qD : ℕ) [NeZero N] {R T : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] [Fintype T] [DecidableEq T] (hℓ : ℓ ≤ N)
    (F : PRF (ZMod N) R) (G : PRF (ZMod N × (Fin ℓ → R)) T)
    (A : OAdv (((Fin ℓ → R) × (Fin ℓ → R)) ⊕ ((ZMod N × (Fin ℓ → R)) × T))
      (Option ((ZMod N × (Fin ℓ → R)) × T) ⊕ Option (Fin ℓ → R)) Bool) :
    advCCA (EtM (ctr N ℓ F) (prfMac G)) qE qD A ≤
      advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) false) +
        advPRF F (ctrRed N ℓ qE (cpaRed (ctr N ℓ F) (prfMac G)
          (cpaOfCca (EtM (ctr N ℓ F) (prfMac G)) A)) true) +
        ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) +
        2 * qD * (advPRF G (macRed (intRed (ctr N ℓ F) (prfMac G) qE qD
          (intOfCca (EtM (ctr N ℓ F) (prfMac G)) A))) + 1 / (Fintype.card T : ℝ)) := by sorry

end CitySE
