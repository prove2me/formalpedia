-- Prove2me | Theorems.hex_ba.hex_25.Thm_TargetingNoTransfers_lemma_1
-- name    : TargetingNoTransfers.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:31.205763+00:00
-- url     : https://prove2.me/theorems/ba251c34-9035-5dcb-a7a5-61eff30dffe9
-- title:
--   Lemma 1 — the original problem and Problem 1 are equivalent (conditional expectation and v ↦ x(v/Σv))
-- statement:
--   In the model of Section 3 ($V\subset\mathbb R^N_+$ bounded, $F$ on $V$ with $F(\{0\})=0$ and $F(v_i>0)>0$ for all $i$, $s\gg0$), let $G$ be the law of $\Theta=V/\sum_jV_j$ and $\lambda$ a version of $E[\sum_jV_j\mid\Theta]$.
--   1. For every $y:V\to\mathbb R^N_+$ feasible in the original problem there is $x:\Gamma\to\mathbb R^N_+$ with $x(\theta)=E[y(V)\mid\Theta=\theta]$ a.e., feasible in Problem 1, and $\int_Vv\cdot y(v)\,dF(v)=\int_\Gamma\lambda(\theta)\,\theta\cdot x(\theta)\,dG(\theta)$ (3).
--   2. Conversely, for every $x$ feasible in Problem 1, $y(0)=0$, $y(v)=x(v/\sum_iv_i)$ ($v\ne0$) is feasible in the original problem and satisfies (3).
--
--   The identity $x(\theta)=E[y(V)\mid\Theta=\theta]$ $G$-a.e. is written as $x\circ\Theta=E[y(V)\mid\sigma(\Theta)]$ $F$-a.e., componentwise.
--
--   Differences from the source:
--   - generalization: Assumption 1 on G (imposed throughout from p. 10) → not assumed: G is the law of Θ, with no density hypothesis; reason: neither the statement nor the proof uses a density; the statement under Assumption 1 is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Lemma 1, p. 11

import Mathlib
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1

open MeasureTheory

namespace TargetingNoTransfers

/-- **Lemma 1** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Lemma 1, p. 11). For every feasible `y : V → ℝ^N_+` there is `x : Γ → ℝ^N_+`
with `x(θ) = E[y(V) ∣ Θ = θ]` a.e. that is feasible in Problem 1, and the welfare of `y` equals
the renormalized welfare `∫_Γ λ(θ) θ·x(θ) dG(θ)` of `x` (3). Conversely, for every `x` feasible
in Problem 1, `y(0) = 0`, `y(v) = x(v/∑ v_i)` (`v ≠ 0`) is feasible in the original problem and
satisfies (3).

**Formalization Note.**
* The model is Section 3's (`IsValueModel`), `G = F ∘ normalize⁻¹`, `λ` any measurable version
  of `E[∑_j V_j ∣ Θ]`. Problem 1 is stated for this `G` without Assumption 1 (the lemma does not
  use a density).
* `x(θ) = E[y(V) ∣ Θ = θ]` `G`-a.e. is written as `x ∘ Θ = E[y ∣ σ(Θ)]` `F`-a.e., componentwise
  (Doob–Dynkin).
-/
theorem lemma_1 {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (lam : Pt N → ℝ)
    (hN : 2 ≤ N) (hF : IsValueModel V F) (hs : ∀ i, 0 < s i) (hlam : IsWeightOf F lam) :
    (∀ y : Pt N → Pt N, FeasibleOrig V F s y →
      ∃ x : Pt N → Pt N,
        (∀ i, (fun v => x (normalize v) i) =ᵐ[F]
          F[fun v => y v i | MeasurableSpace.comap normalize inferInstance]) ∧
        IsFeasible1 (F.map normalize) s x ∧
        welfareOrig F y = objective1 (F.map normalize) lam x) ∧
    (∀ x : Pt N → Pt N, IsFeasible1 (F.map normalize) s x →
      FeasibleOrig V F s (fun v => if v = 0 then 0 else x (normalize v)) ∧
        welfareOrig F (fun v => if v = 0 then 0 else x (normalize v)) =
          objective1 (F.map normalize) lam x) := by sorry

end TargetingNoTransfers
