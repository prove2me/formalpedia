-- Prove2me | Theorems.hex_a2.hex_0d.Thm_DeliberationMatching_lemma_5_7
-- name    : DeliberationMatching.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:03.203846+00:00
-- url     : https://prove2.me/theorems/a20d119b-448a-5f4e-8a76-4a32c0fdf1cd
-- title:
--   Lemma 5.7 — prefix property of $A$-optimal and $C$-optimal matchings
-- statement:
--   In the mass model (finite support, masses $\rho$, the fixed convention $X\ge0\Leftrightarrow AC$ and $A\succ C\Leftrightarrow X(u)+X(v)\ge0$): for every $A$-optimal $(A,C)$ mass matching there is another $A$-optimal one with the same mass $W_{AC}$ of $A\succ C$ pairs that (i) takes place between the $W_{AC}$ masses of highest $X(u)\ge0$ and highest $X(v)<0$ and (ii) couples these two blocks counter-monotonically (higher $X(u)$ with lower $X(v)$). The same holds for $C$-optimal $(C,B)$ mass matchings with $Y$ ($CB=\{Y\ge0\}$, $BC=\{Y<0\}$, $C\succ B\Leftrightarrow Y(u)+Y(v)\ge0$).
--
--   Differences from the source:
--   - reading: instance I; the W_AC masses of highest X(u) ⩾ 0 and highest X(v) < 0 → mass model (finite support, masses ρ, the fixed tie convention of Definition 5.1); the favourable part's marginals are the top slices by X of AC and of CA, a boundary value split arbitrarily; reason: Lemma 5.7 is stated for the Section 5.2 relaxation ('mass W_AC'); slices are defined value by value because points with equal X are interchangeable
--   - reading: an equivalent version holds for the (C, B) matching → a second conjunct for Y with C-optimal mass matchings; reason: the same statement with X replaced by Y, as printed
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.7, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_c6.hex_63.Def_DeliberationMatching_MassMatching

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.7 (Prefix property of optimal matchings)** (arXiv:2511.00986v2, p. 17), in the mass
model of Section 5.2. For every `A`-optimal `(A, C)` mass matching (driven by `X`) there is another
`A`-optimal one with the same mass `W_AC` of `A ≻ C` pairs whose `A ≻ C` pairs take place between
the `W_AC` masses of highest `X(u) ≥ 0` and highest `X(v) < 0`, coupled counter-monotonically;
and the same holds for `C`-optimal `(C, B)` mass matchings driven by `Y` (`CB = {Y ≥ 0}`,
`BC = {Y < 0}`, `C ≻ B` iff `Y(u) + Y(v) ≥ 0`). -/
theorem lemma_5_7 {V : Type} [Fintype V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ) (X Y : V → ℝ) :
    (∀ μ, IsOptimalMassMatching ρ X (fixedTies ρ) μ →
      ∃ μ', IsOptimalMassMatching ρ X (fixedTies ρ) μ' ∧
        winMass X (fixedTies ρ) μ' = winMass X (fixedTies ρ) μ ∧ HasPrefixProperty ρ X μ') ∧
    (∀ ν, IsOptimalMassMatching ρ Y (fixedTies ρ) ν →
      ∃ ν', IsOptimalMassMatching ρ Y (fixedTies ρ) ν' ∧
        winMass Y (fixedTies ρ) ν' = winMass Y (fixedTies ρ) ν ∧ HasPrefixProperty ρ Y ν') := by sorry

end DeliberationMatching
