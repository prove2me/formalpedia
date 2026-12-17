-- Prove2me | Theorems.hex_96.hex_54.Thm_TargetingNoTransfers_theorem_3
-- name    : TargetingNoTransfers.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:10.43331+00:00
-- url     : https://prove2.me/theorems/96540dab-33ee-5dc9-b85b-f37cd0a7894c
-- title:
--   Theorem 3 — observable groups: each group is active (s_r ≫ 0) or excluded (s_r = 0), with sufficient conditions for each
-- statement:
--   In the observable-group model (standing assumptions of Section 9, including Assumption 2), let $(s_1,\dots,s_R)$ solve (12). Then for every group $r$:
--   1. either $s_r\gg0$ (active) or $s_r=0$ (excluded);
--   2. (i) if $\max_{k\ne r}\eta_{ki}\ge v_{ri}$ for every good $i$, with at least one strict inequality, then $s_r=0$;
--   3. (ii) if there is a nonempty set of goods $B$ with $\sum_{i\in B}s_i(\eta_{ri}-\max_{l\ne r}v_{li})>\sum_{i\notin B}s_i(\max_{l\ne r}v_{li}-\max_{k\ne r}\eta_{ki})$ (13), then $s_r\gg0$.
--
--   Differences from the source:
--   - generalization: group weights λ_r(θ) = E[Σ_j V_j | r, Θ = θ] and type laws G_r derived from the groups' value distributions → abstract group primitives (π_r, λ_r, g_r, s) satisfying the Section 9 standing assumptions; reason: every value-derived family has these properties (bounded λ_r because values are bounded); the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - reading: λ_r : Γ → R_+ the expected scale of values in group r (Section 9) → λ_r measurable, nonnegative and bounded on Γ (GroupPrimitives.Standing); reason: groupwise analogue of the baseline's bounded λ (p. 10; values are bounded); it makes v_ri the finite supremum printed
--   - encoding: Assumption 2: Θ_B has a density g_{r,B} with g_{r,B} and its first weak derivatives square-integrable → existence of g_{r,B} (w.r.t. the normalized (|B|−1)-dimensional Hausdorff measure on the face Γ_B) and of a weak gradient along Γ_B in L², characterized by the weak-derivative identity; reason: Mathlib has no Sobolev spaces; this is the definition of H¹ on the face
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Theorem 3, p. 26

import Mathlib
import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups

open MeasureTheory

namespace TargetingNoTransfers

/-- **Theorem 3** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Theorem 3, p. 26). Let `(s_1, …, s_R)` solve (12). Then every group `r`
is either active, `s_r ≫ 0`, or excluded, `s_r = 0`. Moreover: (i) group `r` is excluded if
`max_{k≠r} η_ki ≥ v_ri` for every good `i`, with at least one strict inequality; (ii) group `r` is
active if there is a nonempty set of goods `B` with
`∑_{i∈B} s_i (η_ri − max_{l≠r} v_li) > ∑_{i∉B} s_i (max_{l≠r} v_li − max_{k≠r} η_ki)` (13).

**Formalization Note.** The Section 9 standing assumptions (`R ≥ 2`, `π_r > 0`, `∑ π_r = 1`,
`s ≫ 0`, `λ_r` measurable, bounded and nonnegative on `Γ`, Assumption 2); `s_i` in (13) is the
total supply; `v_ri` is the printed `sup_{θ∈Γ} λ_r(θ) θ_i`.
-/
theorem theorem_3 {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N)
    (hsr : SolvesOuter GP sr) :
    ∀ r : Fin R,
      ((∀ i, 0 < sr r i) ∨ (∀ i, sr r i = 0)) ∧
      ((∀ i, vGroup GP r i ≤ maxOther (fun k => etaGroup GP k i) r) →
        (∃ i, vGroup GP r i < maxOther (fun k => etaGroup GP k i) r) → ∀ i, sr r i = 0) ∧
      ((∃ B : Finset (Fin N), B.Nonempty ∧
          ∑ i ∈ Bᶜ, GP.s i * (maxOther (fun l => vGroup GP l i) r -
              maxOther (fun k => etaGroup GP k i) r) <
            ∑ i ∈ B, GP.s i * (etaGroup GP r i - maxOther (fun l => vGroup GP l i) r)) →
        ∀ i, 0 < sr r i) := by sorry

end TargetingNoTransfers
