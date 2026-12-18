-- Prove2me | Theorems.hex_d4.hex_4d.Thm_SelectionBiasReg_theorem_B_1
-- name    : SelectionBiasReg.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:20.391159+00:00
-- url     : https://prove2.me/theorems/d44d5e9d-d19e-51bc-9044-e8441779ea0e
-- title:
--   Theorem B.1 — cover size of the censored family: $M(\varepsilon)\le N_FN_SN_DN_Q$ (corrected: candidate density notation)
-- statement:
--   Fix $\varepsilon\in(0,1)$, $\sigma\in(0,1]$, $\eta\in(0,1)$, $L_Q>0$ and a distribution $\mu$ on $\mathbb R^d\times\mathbb R$. Suppose $F$, $S$, $D$, $Q$ have finite covering numbers $N_F=N_{\sigma\eta\varepsilon/(24L_Q),L^1(\mu_X)}(F)$, $N_S=N_{\sigma^2\eta\varepsilon/12,L^1(\mu)}(S)$, $N_D=N_{\eta\varepsilon/24,TV}(D)$ and $N_Q=N_{\eta\varepsilon/48,TV}(Q)$. Suppose also that each $D$ is $\sigma$-smooth w.r.t. $\mu_X$, each $Q$ is $\sigma$-smooth w.r.t. $\mu_Y$ and $L_Q$-Lipschitz under translations, and each $P_{f,D,Q}$ is $\sigma^2$-smooth w.r.t. $\mu$. Then $\{C_\theta:\theta\in F\times S\times D\times Q\}$ has an $\varepsilon$-cover in total variation of size $M(\varepsilon)\le N_FN_SN_DN_Q$.
--
--   Differences from the source:
--   - correction: the setup (p. 52) writes the candidate's density as $D^\star(x)Q(y-f(x))s(x,y)$ → each $C_\theta$ is the censored law of its own tuple (covariate law $D$); reason: notation slip: Step 2 defines $g(x,y):=D(x)Q(y-f(x))s(x,y)$
--   - encoding: covering numbers of Definition 12 for $[0,1]$-valued classes → $\mathbb N\cup\{\infty\}$-valued covering numbers for any distance, external covers; reason: also covers the real-valued class $F$; never a junk value
--   - encoding: items 3–5 (smoothness, translation-Lipschitz noise) → `Assumption1 F D Q μ σ L_Q`; reason: same conditions bundled
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: feature space $\mathcal X\subseteq\mathbb R^d$ (the reference law $\mu$ lives on $\mathbb R^d\times\mathbb R$) → $\mathcal X=\mathbb R^d$; reason: a class on $\mathcal X\subseteq\mathbb R^d$ embeds by extending every regressor and selector by one fixed function off $\mathcal X$ and every law by zero mass there; distances, covering numbers and censored laws are unchanged
--   - encoding: $\sigma$-smoothness $P(z)\le\mu_0(z)/\sigma$ on $\mathrm{supp}(P)$ → $P(A)\le\mu_0(A)/\sigma$ for measurable $A$; reason: same condition for laws with densities
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem B.1, p. 52

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem B.1 (Cover-Size)** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1,
Theorem B.1, p. 52; corrected: candidate density notation). Fix `ε ∈ (0, 1)`, `σ ∈ (0, 1]`,
`η ∈ (0, 1)`, `L_Q > 0` and a distribution `μ` on `ℝ^d × ℝ` with marginals `μ_X`, `μ_Y`. Suppose
1. `F` has a finite covering number `N_F = N_{(ση/(24 L_Q)) ε, L¹(μ_X)}(F)`;
2. `S` has a finite covering number `N_S = N_{σ²ηε/12, L¹(μ)}(S)`;
3. `D` has a finite covering number `N_D = N_{(η/24) ε, TV}(D)`, and each `D ∈ D` is `σ`-smooth
   w.r.t. `μ_X`;
4. `Q` has a finite covering number `N_Q = N_{ηε/48, TV}(Q)`, and each `Q ∈ Q` is `σ`-smooth w.r.t.
   `μ_Y` and `L_Q`-Lipschitz under translations in `L¹`;
5. every `P_{f,D,Q}`, `(f, D, Q) ∈ F × D × Q`, is `σ²`-smooth w.r.t. `μ`.
Then the family `C(F, S, D, Q) = {C_θ : θ ∈ F × S × D × Q}` admits an `ε`-cover in total
variation of size `M(ε) ≤ N_F · N_S · N_D · N_Q`.

**Formalization Note.** Conditions 3–5 together are `Assumption1 F D Q μ σ L_Q`. The conclusion
bounds the (`ℕ∞`-valued, external) TV covering number of the family by the product. The paper's
setup on p. 52 writes the candidate's non-null density as `D⋆(x) Q(y − f(x)) s(x, y)`; the
candidate's own covariate law `D(x)` is meant (Step 2 defines `g(x, y) := D(x) Q(y − f(x)) s(x, y)`),
and here every `C_θ` is the censored law of its own tuple (notation correction). Covers are
external, as in Definition 12. -/
theorem theorem_B_1 {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hη : 0 < η) (hη1 : η < 1) (hL : 0 < LQ) (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ]
    (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ)) (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ))
    (hcl : ClassesWF F S D Q)
    (hF : coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNum tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNum tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) :
    coverNum tvDistE ε (Tuple.law '' cartesian F S D Q) ≤
      coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNum tvDistE (η / 24 * ε) D * coverNum tvDistQ (η * ε / 48) Q := by sorry

end SelectionBiasReg
