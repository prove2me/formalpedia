-- Prove2me | Theorems.hex_cf.hex_20.Thm_CityOneMore_ct_kt_equiv
-- name    : CityOneMore.ct_kt_equiv
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:18.098187+00:00
-- url     : https://prove2.me/theorems/cf2075d2-5b07-5c75-85f7-b4e1eee634e7
-- title:
--   Chosen-target and known-target one-more inversion are equivalent for prime exponents
-- statement:
--   Let $\varphi$ be an automorphism of a finite commutative group $G$ with $\varphi^{-1}(x)=x^e$ for a prime $e$ (RSA with prime public exponent). In the known-target game $\mathrm{Adv}^{\mathrm{kt}}_m$ the adversary gets $m+1$ uniform targets and at most $m$ evaluations of $\varphi$ and must output $\varphi$ of all targets; in the chosen-target game $\mathrm{Adv}^{\mathrm{ct}}_{n,m}$ it gets $n$ uniform targets and must output $\varphi$ on $m+1$ distinct targets of its choice. (i) For all $n,m$ and every chosen-target adversary $A$,
--   $$\prod_{i=1}^{m+1}\Big(1-\frac1{e^{i}}\Big)\cdot\mathrm{Adv}^{\mathrm{ct}}_{n,m}(A)\le\mathrm{Adv}^{\mathrm{kt}}_m(\mathrm{ctktRed}(A)),$$
--   where $\mathrm{ctktRed}$ is the fixed reduction of the definition file: it gives $A$ the targets $y_j=\prod_k\bar y_k^{\rho_{jk}}\,r_j^{e}$ for uniform $\rho_{jk}\in\{0,\dots,e-1\}$ and $r_j\in G$, forwards oracle queries, and solves the linear system in the exponent with the integer adjugate and Bézout coefficients. (ii) For every known-target adversary $B$, $\mathrm{Adv}^{\mathrm{kt}}_m(B)\le\mathrm{Adv}^{\mathrm{ct}}_{m+1,m}(\mathrm{ktAsCt}(B))$.
-- source:
--   M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002 (equivalence of the chosen-target and known-target one-more-RSA-inversion problems for prime $e$). Theorem number not verified against the paper

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **Chosen-target and known-target one-more inversion are equivalent (BNPS, equivalence theorem).**
Let `e` be prime and let the public direction be `φ⁻¹ x = x ^ e` (RSA with prime exponent).
(i) For every chosen-target adversary `A` on `n` targets with `m` oracle queries, the fixed
reduction `ctktRed` satisfies
```
∏_{i=1}^{m+1} (1 - e^{-i}) · Adv^{ct}_{n,m}(A) ≤ Adv^{kt}_m(ctktRed e n m A).
```
(ii) Conversely every known-target adversary is a chosen-target adversary on `m + 1`
targets: `Adv^{kt}_m(B) ≤ Adv^{ct}_{m+1,m}(ktAsCt B)`. -/
theorem ct_kt_equiv {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (gap : Bool) (φ : G ≃* G) (e : ℕ) [Fact e.Prime] [NeZero e]
    (hφ : ∀ x, φ.symm x = x ^ e) (n m : ℕ) (A : CTAdv G n m) (B : KTAdv G m) :
    (∏ i ∈ Finset.range (m + 1), (1 - 1 / (e : ℝ) ^ (i + 1))) * advCT gap φ n m A
        ≤ advKT gap φ m (ctktRed e n m A) ∧
      advKT gap φ m B ≤ advCT gap φ (m + 1) m (ktAsCt B) := by
  sorry
end CityOneMore
