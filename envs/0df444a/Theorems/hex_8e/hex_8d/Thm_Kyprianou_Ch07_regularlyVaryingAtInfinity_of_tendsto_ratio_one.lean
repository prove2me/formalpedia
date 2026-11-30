-- Prove2me | Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
-- name    : Kyprianou.Ch07.regularlyVaryingAtInfinity_of_tendsto_ratio_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:52:07.62884+00:00
-- url     : https://prove2.me/theorems/8e8d46f1-4404-5c4d-9f5d-f175003b163a
-- title:
--   Regular variation at infinity is preserved under asymptotic equivalence
-- statement:
--   Let $F, G : \mathbb{R} \to \mathbb{R}$ be functions that are positive at every $x > 0$, and let $\rho \in \mathbb{R}$. Suppose that $F$ and $G$ are asymptotically equivalent at infinity, in the sense that
--
--   $$\lim_{x \to \infty} \frac{F(x)}{G(x)} = 1,$$
--
--   and suppose that $G$ is regularly varying at infinity with index $\rho$: for every $\lambda > 0$,
--
--   $$\lim_{x \to \infty} \frac{G(\lambda x)}{G(x)} = \lambda^{\rho}.$$
--
--   Then $F$ is regularly varying at infinity with the same index $\rho$.
--
--   Regular variation is a property of the tail scale of a positive function, and the lemma records that it depends only on the asymptotic equivalence class of the function: a factor that tends to $1$ cannot change the index. Facts of this form are what make regular variation a usable classification of tail behaviour, since in practice a tail is rarely known exactly, only up to a factor tending to $1$.
--
--   Formalization note: this is the transfer step behind the second conclusion of Kyprianou's Lemma 7.15. There the tail $\mathbb{P}(H > x)$ of a nonnegative infinitely divisible law is first shown to be asymptotic to its Levy tail $\Pi_H(x, \infty)$; the present lemma then moves the regular variation of $\Pi_H(x, \infty)$ across that equivalence to $\mathbb{P}(H > x)$ itself.
-- source:
--   Kyprianou (2006), first edition, Lemma 7.15 (p. 202), transfer step for the second conclusion; cf. Bingham, Goldie & Teugels (1987), Regular Variation, §1.2 (regular variation depends only on the asymptotic equivalence class).

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Regular variation at infinity is preserved under asymptotic equivalence:
if `F x / G x → 1` as `x → ∞` and `G` is regularly varying with
index `rho`, then `F` is regularly varying with the same index `rho`. -/
theorem regularlyVaryingAtInfinity_of_tendsto_ratio_one
    {F G : Real → Real} {rho : Real}
    (hF : ∀ x : Real, 0 < x → 0 < F x)
    (hG : ∀ x : Real, 0 < x → 0 < G x)
    (hRatio : Tendsto (fun x : Real => F x / G x) atTop (nhds (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity G rho) :
    Kyprianou.Ch05.RegularlyVaryingAtInfinity F rho := by
  sorry

end Kyprianou.Ch07
