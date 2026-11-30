-- Prove2me | Theorems.hex_6d.hex_de.Thm_IDPDilation_corollary_15
-- name    : IDPDilation.corollary_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:55.370489+00:00
-- url     : https://prove2.me/theorems/6dde11be-9732-5e59-835c-2dc2c248d6fd
-- title:
--   Bounded primal treedepth: the IDP after a $2^{2^{\Delta^{2^{O(d)}}}}$-dilation (Ligthart, Corollary 15)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M$ (the source gives $M=2^{2^{\Delta^{2^{O(d)}}}}$) such that the class of all integer matrices $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ of primal treedepth at most $d$, for any $m,n$, has the integer decomposition property after an $M$-dilation. That is, for every such $A$ and every $b\in\mathbb Z^m$, the polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}: Ax=b\}$$
--
--   has the IDP: for every $k\ge0$, every integer point of $k$ times it is a sum of $k$ of its integer points.
--
--   Together with the periodic convexity theorem (Theorem 1), this yields the dilation factor used for value functions of IPs with bounded primal treedepth, including two-stage stochastic IPs.
--
--   **Formalization Note** Primal treedepth at most $d$ is `IDPDilation.DualTDLe A.transpose d Finset.univ`. The IDP after dilation uses the platform's `IDPAfterDilation`. Only the existence of $M$ is stated, since the source's bound is asymptotic.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2.2, p. 13, Corollary 15; proof in Appendix B, pp. 35–36 (induction on topological height, Lemma 14, Klein–Reuter ℓ∞-Graver bound). Cited as [Lig26] in the mission source, where it gives the primal treedepth case of Proposition 11.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem corollary_15 (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2.transpose d Finset.univ} M := by sorry

end IDPDilation
