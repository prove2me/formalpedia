-- Prove2me | Theorems.hex_cc.hex_6b.Thm_CityLWEForms_many_secrets
-- name    : CityLWEForms.many_secrets
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:48.401422+00:00
-- url     : https://prove2.me/theorems/cc6b577f-a741-5119-a567-800e0f9cb2d7
-- title:
--   LWE with $k$ secrets under one matrix: hybrid bound
-- statement:
--   Throughout, $q\ge1$ is a modulus, an **instance** is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$, a distribution is the image of uniform coins from a nonempty finite set, and $\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D)$ is the absolute difference between the acceptance probabilities of a distinguisher $D$ (an arbitrary function of finite uniform coins and an instance) on $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$, and on a uniform pair $(A,u)$.
--
--   The **$k$-secret** advantage $\mathrm{Adv}^{\mathrm{mlwe}}_{k,\sigma,\chi}(D)$ is the advantage of $D$ between $(A,(As_j+e_j)_{j<k})$, with $A$ uniform and independent $s_j\leftarrow\sigma$, $e_j\leftarrow\chi^m$, and a uniform $(A,(u_j)_{j<k})$. For $j<k$ the hybrid reduction $\mathsf{hybRed}_j D$ receives a single-secret instance $(A,b)$ and runs $D$ on $(A,(y_l)_{l<k})$, where $y_l$ is uniform for $l<j$, $y_j=b$, and $y_l=As_l+e_l$ with fresh $s_l\leftarrow\sigma$, $e_l\leftarrow\chi^m$ for $l>j$; all fresh values come from the coins of the reduction. Then for all $\sigma$, $\chi$ and $D$,
--
--   $$
--   \mathrm{Adv}^{\mathrm{mlwe}}_{k,\sigma,\chi}(D)\le\sum_{j<k}\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(\mathsf{hybRed}_j D).
--   $$
--
--   This is the hybrid argument behind matrix-secret LWE as used in key exchange and packed encryption.
--
--   **Formalization Note** The reductions `hybRed σ χ j` are fixed functions depending only on $\sigma,\chi,j$; their coins contain full arrays of secrets, errors and uniform vectors, of which only the needed entries are used.
-- source:
--   cf. C. Peikert, V. Vaikuntanathan, B. Waters, A framework for efficient and composable oblivious transfer, CRYPTO 2008, https://eprint.iacr.org/2007/348 — hybrid argument over the secrets (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Many secrets. A distinguisher `D` between `(A, (A sⱼ + eⱼ)_{j<k})` and uniform has
advantage at most the sum of the single-secret LWE advantages of the `k` fixed hybrid
reductions `hybRed σ χ j D`. -/
theorem many_secrets {q n m k : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → MInst q n m k → Bool) :
    advMLWE σ χ D ≤ ∑ j : Fin k, advLWE σ χ (hybRed σ χ j.val D) := by sorry

end CityLWEForms
