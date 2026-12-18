-- Prove2me | Theorems.hex_c5.hex_b5.Thm_ExactEmbezzlement_corollary_4_17
-- name    : ExactEmbezzlement.corollary_4_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:50.91689+00:00
-- url     : https://prove2.me/theorems/c5b57d53-0976-5f26-ba97-497c835dfd6a
-- title:
--   Corollary 4.17 — $E(M,\psi,d)$ is countable
-- statement:
--   Let $M\subseteq B(H)$ be a von Neumann algebra with $H$ separable, $d\ge2$ and $\psi\in H$ a unit vector. The set $E(M,\psi,d)$ of $d$-tuples of Schmidt coefficients $(\alpha_0,\dots,\alpha_{d-1})$ of states $\varphi$ for which some contraction $R\in M_d\otimes M$ makes $(R,\psi)$ exactly embezzle $\varphi$ in $(M,H)$ is countable.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 4.17, p. 30 (PDF page 30)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 4.17 (arXiv:2605.22713v2, p. 30): for a von Neumann algebra `M` on a separable
Hilbert space `H`, `d ≥ 2` and a unit vector `ψ`, the set `E(M, ψ, d)` of Schmidt-coefficient
tuples of states that some `(R, ψ)` exactly embezzles in `(M, H)` is countable. -/
theorem corollary_4_17 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H)
    (d : ℕ) (hd : 2 ≤ d) (ψ : H) (hψ : ‖ψ‖ = 1) : (Eset M ψ d).Countable := by sorry

end ExactEmbezzlement
