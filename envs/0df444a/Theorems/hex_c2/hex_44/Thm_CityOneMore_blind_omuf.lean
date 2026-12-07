-- Prove2me | Theorems.hex_c2.hex_44.Thm_CityOneMore_blind_omuf
-- name    : CityOneMore.blind_omuf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:17.47624+00:00
-- url     : https://prove2.me/theorems/c244a998-632e-509b-9ea5-04edd05196bf
-- title:
--   One-more unforgeability of blind FDH signatures from the chosen-target one-more assumption
-- statement:
--   Let $\varphi$ be an automorphism of a finite commutative group $G$ (the secret-key operation; $\varphi=f^{-1}$ for RSA), $M$ a finite message space and $H:M\to G$ a uniform random oracle; the blind FDH signature on $M$ is $\varphi(H(M))$, and a signing session is one evaluation of $\varphi$. A one-more forger $A$ may make at most $q_H$ hash queries and $m$ signing sessions (plus, if $\mathrm{gap}$ holds, unlimited checks $[\varphi(a)=b]$) and wins if it outputs $m+1$ valid signatures on pairwise distinct messages. For all $\mathrm{gap}$, $\varphi$, $q_H$, $m$ and $A$,
--   $$\mathrm{Adv}^{\mathrm{omuf}}_{q_H,m}(A)\le\mathrm{Adv}^{\mathrm{ct}}_{q_H+m+1,\,m}(\mathrm{omufRed}(A)),$$
--   where $\mathrm{Adv}^{\mathrm{ct}}_{n,m}(B)$ is the probability, over $B$'s coins and $n$ uniform targets $y\in G^n$, that $B$, with at most $m$ evaluations of $\varphi$ (and, if $\mathrm{gap}$ holds, unlimited checks $[\varphi(a)=b]$), outputs an injective $\pi:[m+1]\to[n]$ and $x_i=\varphi(y_{\pi(i)})$ for all $i$, and $\mathrm{omufRed}$ is the fixed reduction of the definition file: it answers the $j$-th distinct hashed message with the target $y_j$, forwards signing and check queries one for one, hashes the output messages itself, and outputs their target indices with the forged signatures.
-- source:
--   M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002 (security of Chaum's blind RSA signature under the chosen-target one-more-RSA-inversion assumption); A. Boldyreva, Threshold Signatures, Multisignatures and Blind Signatures Based on the Gap-Diffie-Hellman-Group Signature Scheme, PKC 2003, https://doi.org/10.1007/3-540-36288-6_3 (blind BLS in gap groups, $\mathrm{gap}=\mathrm{true}$). Theorem numbers not verified against the papers

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **One-more unforgeability of blind FDH signatures (BNPS, security of Chaum's scheme;
Boldyreva 2003 for `gap = true`).** For every secret automorphism `φ`
(`φ = f⁻¹` for Chaum's blind RSA signature), every hash budget `qH`, every number `m` of
signing sessions and every one-more forger `A`,
```
Adv^{omuf}(A) ≤ Adv^{ct}_{qH + m + 1, m}(omufRed qH m A).
```
The reduction `omufRed` is fixed, makes one evaluation query per signing session of `A`,
and both budgets `m` are enforced by the oracles. -/
theorem blind_omuf {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type}
    [Fintype M] [DecidableEq M] (gap : Bool) (φ : G ≃* G) (qH m : ℕ)
    (A : OMUFAdv M G m) :
    advOMUF gap φ qH m A ≤ advCT gap φ (qH + m + 1) m (omufRed qH m A) := by
  sorry
end CityOneMore
