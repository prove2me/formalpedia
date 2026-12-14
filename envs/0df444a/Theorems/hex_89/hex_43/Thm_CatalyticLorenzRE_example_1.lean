-- Prove2me | Theorems.hex_89.hex_43.Thm_CatalyticLorenzRE_example_1
-- name    : CatalyticLorenzRE.example_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:14.427062+00:00
-- url     : https://prove2.me/theorems/8943073f-ccf7-52be-914a-5485a0ef69d3
-- title:
--   Example 1 — the HT f-divergence of f(t) = √((t−1)² + 1/16) − 1/4 fails classical-catalytic monotonicity on the Jonathan–Plenio pairs
-- statement:
--   **Example 1.** For $f(t)=\sqrt{(t-1)^2+1/16}-1/4$ and $D_f(A)=\int_0^\infty f''(\gamma)(h_A(\gamma)-e(\gamma))d\gamma$: $D_f$ is a QLD; $|D_f(A)-D_f(B)|\le(1+4/\sqrt{17})\|h_A-h_B\|_\infty$ (E.6); its classical restriction is Lorenz continuous; on finite classical pairs $D_f(X)=\sum_xq_xf(p_x/q_x)$; for $X=(p,u_4)$, $p=(1/2,1/4,1/4,0)$, $Y=(q,u_4)$, $q=(2/5,2/5,1/10,1/10)$, $Z=(r,u_2)$, $r=(3/5,2/5)$: $X\otimes Z\succ_LY\otimes Z$, $D_f(X)=(\sqrt{17}-1)/8$, $D_f(Y)=2/5$, $(\sqrt{17}-1)/8<2/5$, and $h_X(1)=1/4<3/10=h_Y(1)$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: ‖f‖∞ = sup_{γ⩾0} |f(γ)| (9) → `supNorm f = ⨆ γ : Ici 0, |f γ|` (real supremum); reason: every function it is applied to here is bounded (curves take values in [0,1]), so the real supremum is the paper's
--   - encoding: f″ in (E.5) → `d2 fEx` (iterated `derivWithin` on Ici 0); reason: f is smooth, so this is f″ on (0,∞)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Example 1, p. 7

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Example 1** (Failure of classical catalytic monotonicity; arXiv:2607.01712v4, Example 1 and
(36)-(37), p. 7; (E.4)-(E.9), p. 30). For `f(t) = √((t-1)² + 1/16) - 1/4`, the HT divergence
`D_f(A) = ∫₀^∞ f''(γ)(h_A(γ) - e(γ)) dγ` is Lorenz monotone, satisfies
`|D_f(A) - D_f(B)| ⩽ (1 + 4/√17)‖h_A - h_B‖∞` (E.6) and is Lorenz continuous, reduces to
`∑ₓ qₓ f(pₓ/qₓ)` on classical pairs; for `X = (p, u₄)`, `p = (1/2, 1/4, 1/4, 0)`, `Y = (q, u₄)`,
`q = (2/5, 2/5, 1/10, 1/10)`, `Z = (r, u₂)`, `r = (3/5, 2/5)`: `X ⊗ Z ≻_L Y ⊗ Z`,
`D_f(X) = (√17 - 1)/8 < 2/5 = D_f(Y)`, and `h_X(1) = 1/4 < 3/10 = h_Y(1)`. -/
theorem example_1 :
    IsQLD (htFdiv (d2 fEx)) ∧
    (∀ A B : Pair, A.IsQ → B.IsQ →
      |htFdiv (d2 fEx) A - htFdiv (d2 fEx) B| ≤
        (1 + 4 / Real.sqrt 17) * supNorm (fun γ => A.hockey γ - B.hockey γ)) ∧
    LorenzCont (restr (htFdiv (d2 fEx))) ∧
    (∀ X : CPair, X.IsFin → htFdiv (d2 fEx) X.toPair = fdivCl fEx X) ∧
    LorenzGE (exX.toPair.tensor exZ.toPair) (exY.toPair.tensor exZ.toPair) ∧
    htFdiv (d2 fEx) exX.toPair = (Real.sqrt 17 - 1) / 8 ∧
    htFdiv (d2 fEx) exY.toPair = 2 / 5 ∧
    (Real.sqrt 17 - 1) / 8 < 2 / 5 ∧
    exX.curve 1 = 1 / 4 ∧ exY.curve 1 = 3 / 10 ∧ exX.curve 1 < exY.curve 1 := by sorry

end CatalyticLorenzRE
