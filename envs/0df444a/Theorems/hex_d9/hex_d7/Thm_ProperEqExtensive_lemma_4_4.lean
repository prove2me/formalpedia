-- Prove2me | Theorems.hex_d9.hex_d7.Thm_ProperEqExtensive_lemma_4_4
-- name    : ProperEqExtensive.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:50.368073+00:00
-- url     : https://prove2.me/theorems/d9d7960f-4634-58a5-9879-dea59072537e
-- title:
--   Lemma 4.4 — affine decomposition of a pure strategy over B_s with coefficients bounded by d
-- statement:
--   In the context of the proof of Theorem 4.2, every pure strategy $s\in S$ is an affine combination of $B_s=\{s^\sigma:\sigma\in\mathrm{supp}\,s\}$ with coefficients of magnitude at most $d$: $s=\sum_{s^\sigma\in B_s}c(s,\sigma)s^\sigma$, $\sum c(s,\sigma)=1$, $|c(s,\sigma)|\le d$.
--
--   Differences from the source:
--   - reading: s^σ of the surrounding proof → hypothesis IsSec4Ctx (as in Lemma 4.3); reason: local context of the proof of Theorem 4.2
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 4.4, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 4.4, p. 12 (PDF 14), in the context of the proof of Theorem 4.2:
every pure strategy `s` is an affine combination of `B_s = {s^σ : σ ∈ supp s}` with coefficients
of magnitude at most `d`: `s = ∑_{s^σ ∈ B_s} c(s,σ) s^σ`, `∑ c(s,σ) = 1`, `|c(s,σ)| ≤ d`. -/
theorem lemma_4_4 (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel)
    (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    ∃ c : (Fin T.m → ℝ) → ℝ, T.IsAffineRep sel s c := by sorry

end ProperEqExtensive
