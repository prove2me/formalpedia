-- Prove2me | Theorems.hex_ca.hex_13.Thm_QuditUnruh_theorem_13
-- name    : QuditUnruh.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:00.280871+00:00
-- url     : https://prove2.me/theorems/ca13e5f4-c3c4-5070-b6a2-2d8c7ebe224a
-- title:
--   Theorem 13 — CQ and CE trade-off curves of the $1\to k$ universal qudit cloner
-- statement:
--   For $d\ge2$ and $k\ge1$, with $M_k=\binom{k+d-1}{d}$, $H(\alpha/M_k)$ the Shannon entropy of $b\mapsto\frac{\sum_i\mu_ib_i}{M_k}$ on $\{b\in\mathbb N^d:\sum b_i=k\}$ and $H(\gamma/M_k)$ that of $b\mapsto\frac{1+\sum_i\mu_ib_i}{M_k}$ on $\{\sum b_i=k-1\}$:
--
--   1. $\mathcal C_{CQ}(\mathrm{Cl}_{1\to k})$ is the set of $(C,Q)\ge0$ dominated by a point of the convex hull of the points (50), $\big(\log\binom{k+d-1}{d-1}-H(\alpha/M_k),\ H(\alpha/M_k)-H(\gamma/M_k)\big)$, $\mu\in\Delta_d$;
--   2. $\mathcal C_{CE}(\mathrm{Cl}_{1\to k})$ is the set of $(C,E)$ with $C\le c$ and $E\ge e$ for a point $(c,e)$ of the convex hull of the points (51), $\big(\log\binom{k+d-1}{d-1}-\sum_i\mu_i\log\mu_i-H(\gamma/M_k),\ -\sum_i\mu_i\log\mu_i\big)$, $\mu\in\Delta_d$.
--
--   Differences from the source:
--   - reading: "the CQ (CE) trade-off curve that bounds the … capacity region … is given by the convex hull over the points (50) ((51))" → C_CQ = {(C,Q) ≥ 0 dominated by a point of conv(points (50))}; C_CE = {(C,E) : C ≤ c, E ≥ e for some (c,e) ∈ conv(points (51))}; reason: the region bounded by the curve; E in CE is consumption (14)
--   - reading: H(α(b_1, …, b_d)/C(k+d−1, d)) with "α(b) = Σ μ_i b_i such that Σ b_i = k" → Shannon entropy of the distribution b ↦ α(b)/M_k over {b : Σ b_i = k} (similarly γ over Σ b_i = k − 1), 0 log 0 = 0; reason: it is a normalized distribution (Σ_b α(b) = M_k = Σ_b γ(b)), as in (61), (67)
--   - reading: μ_1, …, μ_d in (51) (implicit range) → μ ∈ Δ_d (stdSimplex ℝ (Fin d)); reason: μ is the parameter of the ensemble (45)/(52), a probability vector
--   - reading: CE one-state region (13)-(14): C ≤ I(AX;B), E ≥ H(A|X) → no constraint C ≥ 0 in the CE regions; reason: the printed inequalities (13)-(14) carry none (unlike the CQ region); both sides of the identity use the same convention
--   - encoding: states (11) with pure φ_x^{AA'} → PureEnsemble: finite alphabet Fin m, distribution p, unit vectors φ_x in ℂ^r ⊗ ℂ^{A'} for a reference of any finite dimension r; reason: this is the class of states (11); every finite alphabet is some Fin m
--   - encoding: I(X;B), I(A⟩BX), I(AX;B) (and I(YX;B), I(Y;B|X), I(Y;E|X)) of the classical-quantum state (11) / (24) → the same quantities expanded in conditional entropies, H(B|X) = Σ_x p_X(x) H(B)_{ρ_x}, I(A⟩BX) = H(B|X) − H(AB|X), I(AX;B) = H(A|X) + H(B) − H(AB|X); reason: standard identities for a classical register X (and Y); same values
--   - encoding: entropies of infinite-dimensional output states → matrices over a countable basis, von Neumann entropy in [0,∞] defined through spectral decompositions in an orthonormal basis of ℓ², and a state enters a region only when the entropies it uses are finite (FiniteEntropies); reason: Lean has no trace-class functional calculus; for every input of these channels the entropies are finite, so the finiteness clause excludes no state
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
--   - encoding: closure of the union (bar over ⋃ in (10), (12), (15), (19)) → closure of the union over n ≥ 1 of (1/n)·C^(1)(N^{⊗n}), tensor powers via the product isometry tensorPow; reason: same definition; the overline is in the PDF but lost in the text layer
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 13, p. 12

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 13, p. 12:
"The CQ trade-off curve that bounds the classically-enhanced quantum capacity region for a
1 → k universal qudit cloner is given by the convex hull over the following set of points:
`(log C(k+d−1, d−1) − H(α(b_1, …, b_d)/C(k+d−1, d)), H(α(b_1, …, b_d)/C(k+d−1, d)) −
H(γ(b_1, …, b_d)/C(k+d−1, d)))` (50). The CE trade-off curve that bounds the
entanglement-assisted classical capacity region for a 1 → k universal qudit cloner is given by
the convex hull over the following points: `(log C(k+d−1, d−1) − ∑_{i=1}^d μ_i log μ_i −
H(γ(b_1, …, b_d)/C(k+d−1, d)), −∑_{i=1}^d μ_i log μ_i)` (51), where
`α(b_1, …, b_d) = ∑_{i=1}^d μ_i b_i` such that `∑_{i=1}^d b_i = k`,
`γ(b_1, …, b_d) = 1 + ∑_{i=1}^d μ_i b_i` such that `∑_{i=1}^d b_i = k − 1`."

Formalization: `μ` ranges over the probability simplex `Δ_d`; `H(α/C(k+d−1,d))` is the Shannon
entropy of the distribution `b ↦ α(b)/C(k+d−1,d)` on `{∑ b_i = k}` (similarly for `γ`); the
region "bounded by the curve" is the set of `(C, Q) ≥ 0` dominated by a point of the hull, and
for CE the set of `(C, E)` with `C` at most and `E` at least that of a point of the hull.
-/

namespace QuditUnruh

/-- **Theorem 13.** For `d ≥ 2` and `k ≥ 1`, the CQ capacity region (10) of the `1 → k`
universal qudit cloner is the region bounded by the convex hull of the points (50), and its CE
capacity region (12) is the region bounded by the convex hull of the points (51), `μ ∈ Δ_d`. -/
theorem theorem_13 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    capCQ (clonerV d k) = cqRegionOf (point50 d k '' stdSimplex ℝ (Fin d)) ∧
    capCE (clonerV d k) = ceRegionOf (point51 d k '' stdSimplex ℝ (Fin d)) := by sorry

end QuditUnruh
