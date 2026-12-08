-- Prove2me | Theorems.hex_c9.hex_20.Thm_AntiSymCheap_corollary_18
-- name    : AntiSymCheap.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:11.073801+00:00
-- url     : https://prove2.me/theorems/c920e4a4-2f0f-5a0a-9dae-a762b934917d
-- title:
--   Corollary 18: pure-state output one-way state generators exist iff polynomially gapped rank-$r$ one-way state generators exist
-- statement:
--   Fix a finite universal gate set $G$ for QPT algorithms. Pure-state output one-way state generators exist if and only if there exist polynomials $r,t$ (with $t\ge1$) such that $1/t$-gapped rank-$r$ one-way state generators (Definition 17) exist. One-way state generators are in the sense of [MY24], with an efficient verifier.
--
--   Differences from the source:
--   - reading: one-way state generators "[MY24]" with QPT KeyGen, StateGen, Ver and negligible functions → the published QIndInf QPT model (uniform polynomial-time generation of circuits over a fixed finite universal gate set G, for every such G), κ(λ)-bit keys, states on m(λ) qubits, a one-bit Ver, correctness and one-wayness against every QPT adversary with t(λ) copies (t ∈ ℕ[X]); negligible = the published Negligible; reason: the paper uses [MY24]'s definition without restating it; this is that definition in a fixed formal QPT model
--   - reading: "polynomials r, t" and "1/t-gapped rank-r" → r, t ∈ ℕ[X] with t(λ) ≥ 1 for all λ; for every key, rank φ_k = r(λ) and every eigenvalue of φ_k is 0 or ≥ 1/t(λ); reason: 1/t must be a positive gap; t(λ) = 0 would make the gap condition vacuous
--   - encoding: "for all k" in Definition 17 and in pure-state output → for every key of length κ(λ); reason: keys are the κ(λ)-bit strings
-- source:
--   arXiv:2610.06737v1, Corollary 18, p. 27

import Mathlib
import Definitions.hex_c9.hex_23.Def_AntiSymCheap_OWSG

/-!
# Corollary 18

arXiv:2610.06737v1, Corollary 18, p. 27 (Definition 17, p. 27; [MY24] definition, p. 26).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap


/-- Corollary 18 (p. 27): pure-state output one-way state generators exist if and only if there
exist polynomials `r, t` such that `1/t`-gapped rank-`r` one-way state generators exist
(QPT algorithms over a fixed finite universal gate set `G`). -/
theorem corollary_18 (G : QiOPoQ.GateSet) (hG : QIndInf.Supplement.IsUniversalGateSet G) :
    (∃ O : OWSGScheme, IsOWSG G O ∧ IsPureOutput G O) ↔
      ∃ r t : Polynomial ℕ, (∀ secpar, 1 ≤ Polynomial.eval secpar t) ∧
        ∃ O : OWSGScheme, IsOWSG G O ∧
          IsGappedRank G O (fun secpar => Polynomial.eval secpar r)
            (fun secpar => 1 / ((Polynomial.eval secpar t : ℕ) : ℝ)) := by sorry

end AntiSymCheap
