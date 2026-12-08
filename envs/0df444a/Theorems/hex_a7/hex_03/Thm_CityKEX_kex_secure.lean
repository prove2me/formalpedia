-- Prove2me | Theorems.hex_a7.hex_03.Thm_CityKEX_kex_secure
-- name    : CityKEX.kex_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:10.8546+00:00
-- url     : https://prove2.me/theorems/a703b764-2afc-5d95-b045-c849e039775d
-- title:
--   Passive security of the LWE key exchange from two normal-form matrix-LWE instances
-- statement:
--   Let $q\ge1$ be even, $n,m,\bar n,\bar m$ arbitrary, and $\chi_a,\chi_b$ samplers on $\mathbb{Z}_q$. For every passive adversary $D$ (an arbitrary function of its coins, the transcript $T=(A,B,B^\prime,C)$ and a candidate key), $$\mathrm{Adv}^{\mathrm{kex}}(D)\le 2\,\mathrm{Adv}^{\mathrm{mlwe}}_{\chi_a,\chi_a}(\mathtt{kexRed1}\ \chi_b\ D)+2\,\mathrm{Adv}^{\mathrm{mlwe}}_{\chi_b,\chi_b}(\mathtt{kexRed2}\ D),$$ where $\mathrm{Adv}^{\mathrm{kex}}(D)=|\Pr[D(T,K)=1]-\Pr[D(T,U)=1]|$ for an honest execution with Bob's key $K$ and an independent uniform $U$, and the right-hand side consists of matrix decision-LWE advantages, with secret and error drawn from the same sampler, of the two fixed reductions of the definitions file: the first on $m$ samples in dimension $n$ with $\bar n$ secrets, the second on $n+\bar n$ samples in dimension $m$ with $\bar m$ secrets. There is no statistical term.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 (passive security of the key-encapsulation mechanism); J. Bos, C. Costello, L. Ducas, I. Mironov, M. Naehrig, V. Nikolaenko, A. Raghunathan, D. Stebila, Frodo: Take off the ring! Practical, quantum-secure key exchange from LWE, CCS 2016, https://eprint.iacr.org/2016/659 (passive security of the key exchange) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Passive security of the key exchange (cf. Peikert 2014, Bos et al. 2016): for even
`q` and every adversary `D`,
`Adv^kex(D) ≤ 2·Adv^mlwe_{n,m,nb,χa,χa}(kexRed1 χb D) + 2·Adv^mlwe_{m,n+nb,mb,χb,χb}(kexRed2 D)`,
two normal-form matrix decision-LWE advantages of the fixed reductions of the definitions
file. There is no statistical term. -/
theorem kex_secure {q : ℕ} [NeZero q] (hq : Even q) (n m nb mb : ℕ) (χa χb : Samp q)
    (D : KEXAdv q n m nb mb) :
    advKEX χa χb D ≤ 2 * advMLWE χa χa (kexRed1 χb D) + 2 * advMLWE χb χb (kexRed2 D) := by sorry

end CityKEX
