-- Prove2me | Theorems.hex_5f.hex_f4.Thm_CityKEX_kex_agree
-- name    : CityKEX.kex_agree
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:11.412359+00:00
-- url     : https://prove2.me/theorems/5ff4c994-53c4-50ea-b0dc-3df534e1d20d
-- title:
--   Exact key agreement after reconciliation when $8B_b((m+n)B_a+1)<q$
-- statement:
--   Let $q\ge1$, let $\chi_a$ be a $B_a$-bounded sampler and $\chi_b$ a $B_b$-bounded sampler on $\mathbb{Z}_q$, and suppose $$8\,B_b\bigl((m+n)B_a+1\bigr)<q.$$ Then for every public matrix $A\in\mathbb{Z}_q^{m\times n}$ and all coins of Alice and Bob in an honest execution of the key exchange, Alice's key $\mathrm{rec}(B^\prime S, C)$ (entrywise, $C=\langle V\rangle_2$ the hint) equals Bob's key $\lfloor V\rceil_2$, as $\bar m\times\bar n$ bit matrices. Agreement holds with probability $1$.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070; J. Bos, C. Costello, L. Ducas, I. Mironov, M. Naehrig, V. Nikolaenko, A. Raghunathan, D. Stebila, Frodo: Take off the ring! Practical, quantum-secure key exchange from LWE, CCS 2016, https://eprint.iacr.org/2016/659 — correctness of the key exchange, in worst-case form for bounded error distributions (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Exact agreement after reconciliation (cf. Peikert 2014, Bos et al. 2016; worst-case
form): if Alice's samples are bounded by `Ba`, Bob's by `Bb`, and
`8·Bb·((m+n)·Ba + 1) < q`, then for every public matrix and all coins Alice's key
`rec(B'S, C)` equals Bob's key. -/
theorem kex_agree {q : ℕ} [NeZero q] (n m nb mb Ba Bb : ℕ) (χa χb : Samp q)
    (ha : χa.Bdd Ba) (hb : χb.Bdd Bb) (hB : 8 * (Bb * ((m + n) * Ba + 1)) < q)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (α : AliceC χa n m nb) (ρ : BobC χb n m nb mb) :
    aliceKey (aliceVal (kexRun χa χb A α ρ).1.2.2.1 (χa.mat α.1)) (kexRun χa χb A α ρ).1.2.2.2 =
      (kexRun χa χb A α ρ).2 := by sorry

end CityKEX
