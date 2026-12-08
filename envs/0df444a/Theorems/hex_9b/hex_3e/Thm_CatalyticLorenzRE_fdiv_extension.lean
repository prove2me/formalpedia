-- Prove2me | Theorems.hex_9b.hex_3e.Thm_CatalyticLorenzRE_fdiv_extension
-- name    : CatalyticLorenzRE.fdiv_extension
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:29.516724+00:00
-- url     : https://prove2.me/theorems/9b3e0254-45ba-5545-95d7-34168182541b
-- title:
--   f-divergence extension (Sec. III, p. 4) — classical f-divergences are Lorenz continuous; with f(1) = 0 their unique QLD extension is the HT f-divergence (19)
-- statement:
--   **f-divergence extension.** Let $f:[0,\infty)\to\mathbb R$ be finite, convex and continuous at $0$, and $D_f(p,q)=\sum_{q_x>0}q_xf(p_x/q_x)$. Then (a) $D_f$ is Lorenz continuous; (b) if $f(1)=0$, $D_f$ has a QLD extension to finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and any two QLD extensions agree; (c) if $f(1)=0$ and $f$ is twice differentiable on $(0,\infty)$ (e.g. $f(r)=r\log_2r$, which gives relative entropy in bits), then $\gamma\mapsto f''(\gamma)(h_A(\gamma)-e(\gamma))$ is integrable for every pair $A$, and $A\mapsto\int_0^\infty f''(\gamma)(h_A(\gamma)-e(\gamma))d\gamma$ (19) is a QLD extending $D_f$ (hence, by (b), it is the extension).
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - generalization: Lorenz continuity stated for f with f(1) = 0 → (a) without f(1) = 0; reason: App. B 3 proves it for every finite convex f continuous at 0; specializes to the printed sentence
--   - reading: "Its unique QLD extension is therefore the HT f-divergence" for general convex f → (b) existence and uniqueness of the QLD extension; the explicit formula (19) only for twice differentiable f in (c); reason: the HT f-divergence of [22] is given by an explicit integral only for twice differentiable f (brief, pitfalls)
--   - reading: "For twice differentiable f" (f : [0,∞) → ℝ) → f differentiable on Ioi 0 and its derivative differentiable on Ioi 0, f″ = `d2 f` (iterated `derivWithin` on Ici 0, the ordinary second derivative on (0,∞)); reason: the page names f(r) = r log₂ r (relative entropy in bits) as an instance of (19), and it is not differentiable at 0, so twice differentiability is read on the open half-line; the integral in (19) is over (0,∞) and never evaluates f″ at 0
--   - generalization: formula (19) → adds the conjunct that the integrand of (19) is integrable for every pair; reason: the integral of (19) is finite (the paper uses it as a real value); the Bochner integral is then the paper's
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, f-divergence extension (Sec. III, p. 4), p. 4

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **f-divergence extension** (arXiv:2607.01712v4, Sec. III, p. 4, with (19) and App. B 3, p. 15).
For finite convex `f : [0, ∞) → ℝ` continuous at zero, the classical f-divergence
`∑_{qₓ>0} qₓ f(pₓ/qₓ)` is Lorenz continuous. If moreover `f(1) = 0`, it has a unique QLD extension;
and for `f` twice differentiable on `(0, ∞)` with `f(1) = 0` (so that `f(r) = r log₂ r`, which the
page names as an instance of (19), is covered) that extension is the HT f-divergence
`D_f(A) = ∫₀^∞ f''(γ)(h_A(γ) - e(γ)) dγ` (19) (a QLD extending the classical f-divergence, with an
integrable integrand). On `(0, ∞)`, `d2 f` is the ordinary second derivative. -/
theorem fdiv_extension (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf0 : ContinuousWithinAt f (Set.Ici 0) 0) :
    LorenzCont (fdivCl f) ∧
    (f 1 = 0 → (∃ D : Pair → ℝ, IsQLD D ∧ Extends D (fdivCl f)) ∧
      ∀ D₁ D₂ : Pair → ℝ, IsQLD D₁ → Extends D₁ (fdivCl f) → IsQLD D₂ →
        Extends D₂ (fdivCl f) → ∀ A : Pair, A.IsQ → D₁ A = D₂ A) ∧
    (f 1 = 0 → DifferentiableOn ℝ f (Set.Ioi 0) →
      DifferentiableOn ℝ (derivWithin f (Set.Ici 0)) (Set.Ioi 0) →
      (∀ A : Pair, A.IsQ →
        IntegrableOn (fun γ => d2 f γ * (A.hockey γ - trivCurve γ)) (Set.Ioi 0)) ∧
      IsQLD (htFdiv (d2 f)) ∧ Extends (htFdiv (d2 f)) (fdivCl f)) := by sorry

end CatalyticLorenzRE
