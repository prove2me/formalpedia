-- Prove2me | Theorems.hex_ac.hex_48.Thm_CityGSW_circuit_noise
-- name    : CityGSW.circuit_noise
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:05.89538+00:00
-- url     : https://prove2.me/theorems/ac48c827-fe60-5489-946e-10a0c95dd2dd
-- title:
--   Noise of a depth-$L$ NAND circuit: factor $(N+1)^L$
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. Let $c$ be a NAND formula over wires $V$, $x:V\to\{0,1\}$, and for every wire $v$ let $C_v$ be a $B$-noisy encryption of the bit $x_v$ under $t$. Then the ciphertext obtained by replacing every gate of $c$ by $\mathrm{NAND}(C,C')=G-C\,G^{-1}(C')$ is a $(N+1)^{L}B$-noisy encryption of the bit $c(x)$, where $L$ is the depth of $c$ (inputs have depth $0$).
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (homomorphic NAND and the depth-$L$ error bound) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Noise of a depth-`L` NAND circuit** (cf. Gentry–Sahai–Waters 2013): if every input
ciphertext encrypts its bit with error at most `B`, the homomorphically evaluated ciphertext
encrypts the circuit's value with error at most `(N + 1)^L · B`, `N = |ι| · k`, `L` the depth.
The case of a single gate is the NAND bound `(N + 1) · B`. -/
theorem circuit_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {V : Type}
    (t : ι → Zq k) (c : Circ V) (x : V → Bool) (cts : V → CT ι k) (B : ℕ)
    (h : ∀ v, Noisy t (cts v) (bitq k (x v)) B) :
    Noisy t (c.evalCT cts) (bitq k (c.eval x)) ((Fintype.card ι * k + 1) ^ c.depth * B) := by
  sorry

end CityGSW
