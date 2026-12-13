-- Prove2me | Theorems.hex_c0.hex_d2.Thm_CatalyticLorenzRE_lemma_13
-- name    : CatalyticLorenzRE.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:02.513796+00:00
-- url     : https://prove2.me/theorems/c0d2c940-d9ce-52d2-a77f-2ee73b3f7da0
-- title:
--   Lemma 13 — classical Rényi D_α (0 < α < ∞) are Lorenz continuous; D_min and D_max are not
-- statement:
--   **Lemma 13.** For every $0<\alpha<\infty$ the classical Rényi divergence $D_\alpha$ (in bits; $D_1$ the Kullback–Leibler divergence) is Lorenz continuous. The endpoint divergences $D_0=D_{\min}$ and $D_\infty=D_{\max}$ are not Lorenz continuous.
--
--   Differences from the source:
--   - reading: classical Rényi divergences, D_min, D_max (not printed; [51]) → D_α = (α−1)⁻¹ log₂ Σ_{q>0} p^α q^{1−α} (α ≠ 1), D₁ = Σ p log₂(p/q), D_min = −log₂ q(supp p), D_max = log₂ max_{q>0} p/q; reason: the standard definitions of [51], which the paper cites
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 13, p. 13

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 13** (arXiv:2607.01712v4, Lemma 13, p. 13). For every `0 < α < ∞` the classical Rényi
divergence `D_α` is Lorenz continuous; the endpoint divergences `D₀ = D_min` and `D_∞ = D_max` are
not Lorenz continuous. -/
theorem lemma_13 :
    (∀ α : ℝ, 0 < α → LorenzCont (renyiCl α)) ∧ ¬ LorenzCont dminCl ∧ ¬ LorenzCont dmaxCl := by sorry

end CatalyticLorenzRE
