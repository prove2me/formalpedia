-- Prove2me | Theorems.hex_65.hex_9e.Thm_SpatialHalfspace_FullLabels_transcript_kraft
-- name    : SpatialHalfspace.FullLabels.transcript_kraft
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:09.86213+00:00
-- url     : https://prove2.me/theorems/659ea9e2-0bff-52e7-a779-23cabf1c03e7
-- title:
--   Kraft inequality for crossing transcripts
-- statement:
--   This is the coding fact behind Lemma 2.6 of the source (the entropy of a prefix-free code is at most its expected length), in Kraft's form.
--
--   Fix a substrate and a protocol $\Pi$ that is legal for some input law (Definition 2.2). Then:
--
--   1. on every terminating execution, every completed edge transcript $T_f$ is a finite binary string;
--   2. fix the random tapes $R$ and a set $E$ of edges, and let $C$ be the set of tuples $\tau=(\tau_f)_{f\in E}$ such that, for every $f\in E$, $\tau_f$ is the completed transcript of $f$ on some terminating execution with tapes $R$. Then
--   $$\sum_{\tau\in C}2^{-\sum_{f\in E}|\tau_f|}\;\le\;1 .$$
--
--   For each edge the completed strings with tapes $R$ form a prefix-free code (condition (i) of legality), whose Kraft sum is at most $1$; the Kraft sum of $C$ is the product of these edgewise sums.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 7, Lemma 2.6 and Definition 2.2(i)

import Definitions.hex_7e.hex_8e.Def_SpatialHalfspace_FullLabels_Protocol

open MeasureTheory
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

open Classical in
/-- Kraft's inequality for the crossing transcripts of a legal protocol (the entropy bound of
Lemma 2.6). On a terminating execution every edge transcript is finite. Fix the tapes `R` and a
set `E` of edges; for each edge the completed strings over all terminating executions with tapes
`R` form a prefix-free code, so the set `C` of transcript tuples on `E` that occur edgewise in
terminating executions satisfies `∑_{τ ∈ C} 2^{-∑_{f ∈ E} |τ_f|} ≤ 1`. -/
theorem transcript_kraft {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) (hlegal : Pr.Legal ν)
    (R : Pr.Tape) (E : Set S.Edge) :
    (∀ x, Pr.Terminates x R → ∀ e, (Pr.transcript x R e).len ≠ ⊤) ∧
    ∑' c : {τ : E → Transcript | ∀ e, ∃ x, Pr.Terminates x R ∧ τ e = Pr.transcript x R e},
        (2⁻¹ : ℝ≥0∞) ^ (∑ e, (c.1 e).len).toNat ≤ 1 := by sorry

end SpatialHalfspace.FullLabels
