-- Prove2me | Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
-- name    : RealQT.proposition_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:13.426394+00:00
-- url     : https://prove2.me/theorems/7bcd3bbe-b5a9-51b8-933c-3211b42e439a
-- title:
--   Proposition B.3 — $(\bar I^{(n)},\bar J^{(n)})$ represent the complex units (corrected: irreducible on $\operatorname{range}\bar I^{(n)}$)
-- statement:
--   Let $n\ge1$. Then
--
--   1. $\bar I^{(n)}=(\bar I^{(n)})^2=-(\bar J^{(n)})^2$ and $\bar J^{(n)}=\bar J^{(n)}\bar I^{(n)}=\bar I^{(n)}\bar J^{(n)}$ (eq. (65));
--   2. the real-linear map $\varphi(a+bi)=a\,\bar I^{(n)}+b\,\bar J^{(n)}$ is multiplicative, $\varphi(zw)=\varphi(z)\varphi(w)$, with $\varphi(1)=\bar I^{(n)}$: it represents the complex units $(1,i)$ in $\mathbb R^{2^n\times2^n}$;
--   3. the range of $\bar I^{(n)}$ is two-dimensional, and the only subspaces of it invariant under $\bar J^{(n)}$ are $0$ and the whole range: the representation is irreducible on $\operatorname{range}\bar I^{(n)}$.
--
--   This is the sense in which $(\bar I^{(n)},\bar J^{(n)})$ is the $n$-fold version of the irreducible two-dimensional real representation $(I,J)$ of $\mathbb C$.
--
--   Differences from the source:
--   - correction: an irreducible representation in $\mathbb R^{2^n\times2^n}$ of the cyclic group $\mathbb Z_2$ → eq. (65), multiplicativity of $\varphi(z)=\operatorname{Re}z\,\bar I^{(n)}+\operatorname{Im}z\,\bar J^{(n)}$, $\dim\operatorname{range}\bar I^{(n)}=2$ and irreducibility under $\bar J^{(n)}$ on that range; reason: as printed the claim cannot hold: $\{\pm\bar I^{(n)},\pm\bar J^{(n)}\}$ is cyclic of order 4, like $\{\pm1,\pm i\}$, and for $n\ge2$ the kernel of $\bar I^{(n)}$ (dimension $2^n-2$) is invariant, so the action on $\mathbb R^{2^n}$ is reducible; the proof establishes eq. (65), and p. 46 describes the pair as the $n$-fold tensor product of the irreducible representation $(I,J)$ of $\mathbb C$
--   - encoding: the $n$-fold matrices for $n\in\mathbb N$ → hypothesis $1\le n$; reason: Definition B.2 defines $\bar I^{(n)},\bar J^{(n)}$ only from $n=1$; Lean's placeholder at $n=0$ is excluded
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 43 (PDF p. 43), Proposition B.3

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition B.3** (p. 43, corrected reading). For `n ≥ 1`:
(i) `Ī⁽ⁿ⁾ = (Ī⁽ⁿ⁾)² = −(J̄⁽ⁿ⁾)²` and `J̄⁽ⁿ⁾ = J̄⁽ⁿ⁾Ī⁽ⁿ⁾ = Ī⁽ⁿ⁾J̄⁽ⁿ⁾` (eq. (65));
(ii) `φ(a + bi) = a Ī⁽ⁿ⁾ + b J̄⁽ⁿ⁾` is multiplicative (a representation of the complex units `(1, i)`,
with `φ(1) = Ī⁽ⁿ⁾`), and it is irreducible on the 2-dimensional subspace `range Ī⁽ⁿ⁾`: no subspace
of `range Ī⁽ⁿ⁾` other than `0` and `range Ī⁽ⁿ⁾` is invariant under `J̄⁽ⁿ⁾`. -/
theorem proposition_B_3 (n : ℕ) (hn : 1 ≤ n) :
    (Ibar n = Ibar n * Ibar n ∧ Ibar n = -(Jbar n * Jbar n) ∧
      Jbar n = Jbar n * Ibar n ∧ Jbar n = Ibar n * Jbar n) ∧
    (∀ z w : ℂ, (z * w).re • Ibar n + (z * w).im • Jbar n =
        (z.re • Ibar n + z.im • Jbar n) * (w.re • Ibar n + w.im • Jbar n)) ∧
    Module.finrank ℝ (LinearMap.range (Matrix.toLin' (Ibar n))) = 2 ∧
    ∀ W : Submodule ℝ ((Fin n → Fin 2) → ℝ),
      W ≤ LinearMap.range (Matrix.toLin' (Ibar n)) →
      (∀ v ∈ W, Matrix.toLin' (Jbar n) v ∈ W) →
      W = ⊥ ∨ W = LinearMap.range (Matrix.toLin' (Ibar n)) := by sorry

end RealQT
