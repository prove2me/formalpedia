-- Prove2me | Theorems.hex_8a.hex_3d.Thm_CityKEX_kex_approx
-- name    : CityKEX.kex_approx
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:13.512645+00:00
-- url     : https://prove2.me/theorems/8a3d80d6-b173-5638-8360-874efdba7568
-- title:
--   Approximate agreement: $|(V-W)_{ij}|\le B_b((m+n)B_a+1)$
-- statement:
--   Let $q\ge1$, $A\in\mathbb{Z}_q^{m\times n}$, Alice's $S\in\mathbb{Z}_q^{n\times\bar n}$, $E\in\mathbb{Z}_q^{m\times\bar n}$ with all entries of absolute value at most $B_a$, and Bob's $S^\prime\in\mathbb{Z}_q^{\bar m\times m}$, $E^\prime\in\mathbb{Z}_q^{\bar m\times n}$, $E^{\prime\prime}\in\mathbb{Z}_q^{\bar m\times\bar n}$ with all entries of absolute value at most $B_b$ (absolute value of the representative in $(-q/2,q/2]$). With $B=AS+E$, $B^\prime=S^\prime A+E^\prime$, $V=S^\prime B+E^{\prime\prime}$ and $W=B^\prime S$, every entry satisfies $$|(V-W)_{ij}|\le B_b\bigl((m+n)B_a+1\bigr).$$
-- source:
--   cf. J. Ding, X. Xie, X. Lin, A simple provably secure key exchange scheme based on the learning with errors problem, 2012, https://eprint.iacr.org/2012/688; J. Bos, C. Costello, L. Ducas, I. Mironov, M. Naehrig, V. Nikolaenko, A. Raghunathan, D. Stebila, Frodo: Take off the ring! Practical, quantum-secure key exchange from LWE, CCS 2016, https://eprint.iacr.org/2016/659 — the correctness computation $V-W=S'E+E''-E'S$ (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Approximate agreement of the unreconciled key exchange (cf. Ding–Xie–Lin 2012,
Bos et al. 2016): if the entries of Alice's `S`, `E` have absolute value at most `Ba` and
those of Bob's `S'`, `E'`, `E''` at most `Bb`, then every entry of
`V - W = S'E + E'' - E'S` has absolute value at most `Bb·((m+n)·Ba + 1)`. -/
theorem kex_approx {q : ℕ} [NeZero q] (n m nb mb Ba Bb : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (S : Matrix (Fin n) (Fin nb) (ZMod q)) (E : Matrix (Fin m) (Fin nb) (ZMod q))
    (S' : Matrix (Fin mb) (Fin m) (ZMod q)) (E' : Matrix (Fin mb) (Fin n) (ZMod q))
    (E'' : Matrix (Fin mb) (Fin nb) (ZMod q))
    (hS : ∀ i j, absZ (S i j) ≤ Ba) (hE : ∀ i j, absZ (E i j) ≤ Ba)
    (hS' : ∀ i j, absZ (S' i j) ≤ Bb) (hE' : ∀ i j, absZ (E' i j) ≤ Bb)
    (hE'' : ∀ i j, absZ (E'' i j) ≤ Bb) (i : Fin mb) (j : Fin nb) :
    absZ ((bobVal (aliceMsg A S E) S' E'' - aliceVal (bobMsg A S' E') S) i j) ≤
      Bb * ((m + n) * Ba + 1) := by sorry

end CityKEX
