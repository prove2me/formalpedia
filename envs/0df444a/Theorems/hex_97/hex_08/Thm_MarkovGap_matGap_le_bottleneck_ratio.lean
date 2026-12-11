-- Prove2me | Theorems.hex_97.hex_08.Thm_MarkovGap_matGap_le_bottleneck_ratio
-- name    : MarkovGap.matGap_le_bottleneck_ratio
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T02:39:49.773348+00:00
-- url     : https://prove2.me/theorems/97082d02-a0ee-5c7f-9d41-9faa1451a940
-- title:
--   Bottleneck (test-function) upper bound on the spectral gap of a reversible Markov generator
-- statement:
--   Let $\kappa$ be a finite state space and let $L=(L_{ij})$ be the generator of an irreducible continuous-time Markov chain on $\kappa$ that is reversible with respect to a probability vector $\pi$. Concretely, $L$ is a real matrix (stored as a complex matrix with vanishing imaginary parts) with
--
--   $$L_{ij}\ge 0\ (i\neq j),\qquad \sum_j L_{ij}=0,\qquad \pi_i>0,\qquad \sum_i\pi_i=1,\qquad \pi_iL_{ij}=\pi_jL_{ji},$$
--
--   and every state can be reached from every other one through transitions of positive rate. Let $\mathrm{gap}(L)$ be the smallest non-zero eigenvalue of $-L$ (the `DaviesMFHeis.matGap` of $L$). Then for every set $S\subseteq\kappa$ with $S\neq\emptyset$ and $S^c\neq\emptyset$,
--
--   $$\mathrm{gap}(L)\;\le\;\frac{Q(S,S^c)}{\pi(S)\,\pi(S^c)},\qquad Q(S,S^c)=\sum_{i\in S}\sum_{j\notin S}\pi_i L_{ij}.$$
--
--   This is the variational (Rayleigh-quotient) characterisation of the spectral gap, $\mathrm{gap}(L)=\min_{f\ \text{non-constant}}\mathcal E(f,f)/\mathrm{Var}_\pi(f)$ with Dirichlet form $\mathcal E(f,f)=\tfrac12\sum_{i,j}\pi_iL_{ij}(f_i-f_j)^2$, evaluated at the test function $f=\mathbf 1_S$, for which $\mathcal E(f,f)=Q(S,S^c)$ and $\mathrm{Var}_\pi(f)=\pi(S)\pi(S^c)$. Irreducibility guarantees that $0$ is a simple eigenvalue (its eigenvectors are the constants), so the smallest non-zero eigenvalue is indeed the minimum of the Rayleigh quotient over non-constant functions.
-- source:
--   Standard; e.g. D. A. Levin, Y. Peres, E. L. Wilmer, Markov Chains and Mixing Times (2nd ed., AMS 2017), Ch. 13: variational characterisation of the spectral gap (Remark 13.8) and the bottleneck-ratio bound in the proof of Theorem 13.10, stated here for continuous-time reversible generators. Used for the upper bound in Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2, proof of Theorem D.7, p. 35.

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies

open Matrix

namespace MarkovGap

theorem matGap_le_bottleneck_ratio {κ : Type} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℂ) (π : κ → ℝ)
    (hreal : ∀ i j, (L i j).im = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (L i j).re)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * (L i j).re = π j * (L j i).re)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < (L a b).re) i j)
    (S : Finset κ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    DaviesMFHeis.matGap L ≤
      (((∑ i ∈ S, ∑ j ∈ Sᶜ, π i * (L i j).re) /
          ((∑ i ∈ S, π i) * (∑ i ∈ Sᶜ, π i)) : ℝ) : EReal) := by sorry

end MarkovGap
