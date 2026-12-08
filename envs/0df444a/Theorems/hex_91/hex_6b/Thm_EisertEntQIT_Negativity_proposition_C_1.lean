-- Prove2me | Theorems.hex_91.hex_6b.Thm_EisertEntQIT_Negativity_proposition_C_1
-- name    : EisertEntQIT.Negativity.proposition_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:15.995051+00:00
-- url     : https://prove2.me/theorems/916bfa3b-5e46-5cac-94bd-2a48979c1cba
-- title:
--   Proposition C.1 — the trace-norm measure $E_T$ is an entanglement monotone
-- statement:
--   Let $\mathcal H=\mathbb C^m\otimes\mathbb C^n$ and $E_T(\sigma)=\min_{\rho\in\mathcal D_\sigma(\mathcal H)}\|\sigma-\rho\|$, where $\mathcal D_\sigma(\mathcal H)$ is the set of separable states with the same marginals $\operatorname{tr}_A$, $\operatorname{tr}_B$ as $\sigma$. Then $E_T$ is an entanglement monotone: (i) $E_T(\sigma)\ge0$ for every state and $E_T(\sigma)=0$ for every separable state; (ii) $E_T$ is convex on finite convex combinations of states; (iii) for every state $\sigma$ and every local generalized measurement by Alice with Kraus operators $A_{i,j}\otimes\mathbb 1_B$, $\sum_i\sum_jA_{i,j}^\dagger A_{i,j}=\mathbb 1_A$, outcome probabilities $p_i$ and final states $\sigma_i$, $\sum_ip_iE_T(\sigma_i)\le E_T(\sigma)$; and the same for every local generalized measurement by Bob.
--
--   Differences from the source:
--   - generalization: $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ ("in the notation of Chapter 2", Eq. (2.26)) → $\mathbb C^m\otimes\mathbb C^n$ for arbitrary finite index types $m$, $n$; reason: equal local dimensions play no role in the definition or the claim; $m=n=\mathrm{Fin}\,N$ is the book's case.
--   - encoding: $\min_{\rho\in\mathcal D_\sigma(\mathcal H)}$ → `sInf` of the values $\|\sigma-\rho\|$; reason: for a state $\sigma$ the set is nonempty and bounded below, and the minimum is attained by compactness, so the values agree.
--   - encoding: Kraus operators $A_{i,j}$, $j=1,2,\dots$ depending on $i$ → one finite Kraus index type for all outcomes; reason: padding with zero operators changes no $p_i$ and no $\sigma_i$, and in finite dimension every completely positive map $X\mapsto\sum_jA_{i,j}XA_{i,j}^\dagger$ has a finite Kraus representation; the book has finitely many outcomes $i=1,\dots,K$.
--   - encoding: final states $\sigma_i=X_i/p_i$ defined only for $p_i>0$ → term $p_i\,E_T(p_i^{-1}X_i)$, which is $0$ when $p_i=0$; reason: zero-probability outcomes do not occur and contribute nothing.
--   - reading: condition (iii) "if one of the parties … say, Alice" → stated for Alice and for Bob; reason: (iii) quantifies over a measurement by either party (§2.2.1, p. 21).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition C.1, p. VII

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
import Definitions.hex_c1.hex_27.Def_EisertEntQIT_Negativity_traceNormMeasure

set_option autoImplicit false

namespace EisertEntQIT.Negativity

/-- **Proposition C.1** (Eisert, arXiv:quant-ph/0610253v1, p. VII). The trace-norm measure
`E_T(σ) = min_{ρ ∈ D_σ(H)} ‖σ − ρ‖` on `ℂ^m ⊗ ℂ^n` is an entanglement monotone (conditions
(i)–(iii) of §2.2.1, for local measurements by Alice and by Bob). The book works on
`ℂ^N ⊗ ℂ^N` ("in the notation of Chapter 2"). -/
theorem proposition_C_1 {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsEntanglementMonotone (traceNormMeasure (m := m) (n := n)) := by sorry

end EisertEntQIT.Negativity
