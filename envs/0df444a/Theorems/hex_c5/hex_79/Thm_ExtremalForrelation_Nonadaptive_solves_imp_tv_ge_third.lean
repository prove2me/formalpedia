-- Prove2me | Theorems.hex_c5.hex_79.Thm_ExtremalForrelation_Nonadaptive_solves_imp_tv_ge_third
-- name    : ExtremalForrelation.Nonadaptive.solves_imp_tv_ge_third
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:46:48.510547+00:00
-- url     : https://prove2.me/theorems/c5794106-bd8e-4a6d-9854-783d11e6673f
-- title:
--   A successful non-adaptive algorithm separates $\mu_0$ and $\mu_1$: $\|\mu_0-\mu_1\|_{TV}\ge 1/3$
-- statement:
--   Throughout, $n$ is a multiple of $4$, $m=n/2$ and $M=2^m$.
--
--   Let $A$ be a randomized non-adaptive algorithm on $\mathbb F_2^n$: a finite probability distribution over seeds $\omega$, each seed fixing a query set $Q_\omega$ and a decision rule mapping transcripts $(f(x),g(x))_{x\in Q_\omega}$ to a bit. Suppose $A$ solves extremal Forrelation with probability at least $2/3$, i.e. on every input $(f,g)$ with $\mathrm{forr}(\chi_f,\chi_g)=(-1)^b$ it outputs $b$ with probability at least $2/3$. Then for some seed $\omega$,
--
--   $$\|\mu_0-\mu_1\|_{TV}\ge\frac13,$$
--
--   where $\mu_s$ is the transcript law at the query set $Q_\omega$ of the hard instance with secret bit $s$.
--
--   This is the step of the proof of Theorem 3 (p. 20) that converts the success requirement into a total-variation lower bound: by Corollary 1 every hard instance with secret bit $s$ is a promised input with answer $s$, so averaging the success probability over the hard distributions shows that the decision rule distinguishes $\mu_0$ from $\mu_1$ with advantage at least $1/3$ on average over the seeds.
-- source:
--   Clément Canonne, Kenny Chen, Julian Mestre, The Quantumly Fast and the Classically Forrious, STOC 2027 submission #61 (October 2026), proof of Theorem 3, Section 3.7, p. 20 (paragraph 'Turning to the in particular statement'). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/61.pdf

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm

open Classical

namespace ExtremalForrelation.Nonadaptive

theorem solves_imp_tv_ge_third {n q : ℕ} (hn : 4 ∣ n) (A : RandNonadaptiveAlg n q)
    (hA : Solves A) :
    ∃ ω : A.Ω, (1 : ℝ) / 3 ≤ tv (mu (A.queries ω) 0) (mu (A.queries ω) 1) := by sorry

end ExtremalForrelation.Nonadaptive
