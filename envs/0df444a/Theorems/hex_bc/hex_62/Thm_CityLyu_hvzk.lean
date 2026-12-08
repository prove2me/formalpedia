-- Prove2me | Theorems.hex_bc.hex_62.Thm_CityLyu_hvzk
-- name    : CityLyu.hvzk
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:41.868052+00:00
-- url     : https://prove2.me/theorems/bc625777-add1-5613-8cd4-5740b790156d
-- title:
--   Exact non-abort honest-verifier zero knowledge
-- statement:
--   Let $\beta\le B$ and let $S\in\mathbb{Z}^{m\times k}$ satisfy $\|Sc\|_\infty\le\beta$ for every challenge; put $T=AS \bmod q$ and $\rho=\frac{2(B-\beta)+1}{2B+1}$. For every transcript $t$, the probability over $y\gets[-B,B]^m$ and $c\gets\mathrm{chal}$ that the honest prover releases $t$ equals $\rho^m$ times the probability over $z\gets[-(B-\beta),B-\beta]^m$ and $c\gets\mathrm{chal}$ that the simulator outputs $(Az-Tc,\,c,\,z)=t$; and the honest prover aborts with probability exactly $1-\rho^m$. Hence, conditioned on not aborting, honest and simulated transcripts are identically distributed, and the simulator uses only $A$ and $T$. An aborted run is modelled as revealing nothing.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 — perfect simulation of the non-aborting runs of the identification scheme; V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- Non-abort honest-verifier zero knowledge, exactly. Assume `‖S c‖∞ ≤ β ≤ B` for all challenges.
For every transcript `t`, the probability (over `y ← [-B,B]^m`, `c ← chal`) that the honest prover
outputs `t` equals `accRate^m` times the probability (over `z ← [-(B-β),B-β]^m`, `c ← chal`) that
the simulator, which sees only `A` and `T = A S`, outputs `t`; and the honest prover aborts with
probability exactly `1 - accRate^m`, whatever the secret. Hence, conditioned on not aborting, the
honest transcript and the simulated transcript are identically distributed. -/
theorem CityLyu.hvzk {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hβ : β ≤ B) (hS : CityLyu.Masks S κ (β : ℤ)) :
    (∀ t : CityLyu.Transcript n m k q,
        CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
            (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = some t)
          = CityLyu.accRate B β ^ m *
            CityLyu.prob (CityLyu.box m ((B : ℤ) - β) ×ˢ CityLyu.chal k κ)
              (fun zc => CityLyu.sim A (CityLyu.pk A S) zc.1 zc.2 = t)) ∧
      CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
          (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = none)
        = 1 - CityLyu.accRate B β ^ m := by sorry
