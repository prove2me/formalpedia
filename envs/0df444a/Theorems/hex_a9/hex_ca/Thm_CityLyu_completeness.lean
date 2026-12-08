-- Prove2me | Theorems.hex_a9.hex_ca.Thm_CityLyu_completeness
-- name    : CityLyu.completeness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:32.953016+00:00
-- url     : https://prove2.me/theorems/a9ca33e7-7b3c-5f6f-9d5f-51dead0c9c45
-- title:
--   Completeness of the identification scheme on non-aborting runs
-- statement:
--   Let $A\in\mathbb{Z}_q^{n\times m}$, $S\in\mathbb{Z}^{m\times k}$, $T=AS \bmod q$ and $b\in\mathbb{Z}$. If the honest prover, run with masking vector $y$ and challenge $c$, does not abort and releases the transcript $(w,c,z)$ (so $w=Ay \bmod q$, $z=y+Sc$ and $\|z\|_\infty\le b$), then the verifier accepts: $Az=w+Tc \pmod q$ and $\|z\|_\infty\le b$. No hypothesis on $y$, $c$, $S$ or $b$ is needed.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35; V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 — correctness of the identification scheme (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- Completeness: whenever the honest prover does not abort, the verifier accepts. (No hypothesis
on `y`, `c`, `S` or `b` is needed; `b = B - β` in the scheme.) -/
theorem CityLyu.completeness {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (b : ℤ) (y : Fin m → ℤ) (c : Fin k → ℤ)
    (t : CityLyu.Transcript n m k q) (ht : CityLyu.honest A S b y c = some t) :
    CityLyu.Verify A (CityLyu.pk A S) b t.1 t.2.1 t.2.2 := by sorry
