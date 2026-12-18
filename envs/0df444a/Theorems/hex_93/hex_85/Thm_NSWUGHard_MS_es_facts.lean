-- Prove2me | Theorems.hex_93.hex_85.Thm_NSWUGHard_MS_es_facts
-- name    : NSWUGHard.MS.es_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:55:47.480825+00:00
-- url     : https://prove2.me/theorems/938582bd-29a2-5762-8533-e51723a0b1a6
-- title:
--   Efron–Stein calculus on $\{0,\dots,q\}^R$
-- statement:
--   Let $f,g:\{0,1,\dots,q\}^R\to\mathbb R$ under the uniform measure and let $f_S$ be the Efron–Stein components defined by inclusion–exclusion of conditional expectations. Then:
--
--   1. (kernel formula) $f_S(y)=\sum_z\prod_{i\in S}\frac{(q+1)\mathbf 1\{y_i=z_i\}-1}{q+1}\prod_{i\notin S}\frac1{q+1}\,f(z)$;
--   2. $\sum_S f_S=f$;
--   3. $\sum_y f_S(y)g_T(y)=0$ for $S\neq T$;
--   4. $(f_S)_T=\mathbf 1\{S=T\}f_S$;
--   5. $f_S$ is an $S$-junta;
--   6. $(T_{1-\gamma}f)_S=(1-\gamma)^{|S|}f_S$;
--   7. $E_if=\sum_{S\not\ni i}f_S$;
--   8. $\mathrm{Inf}_i^{\le d}(f)=\sum_{S\ni i,|S|\le d}\mathbb E[f_S^2]$;
--   9. (Parseval) $\mathbb E[f^2]=\sum_S\mathbb E[f_S^2]$;
--   10. $f\mapsto f_S$ is linear.
--
--   These are the standard facts of Definition 2.2 / 2.3 of the paper, used for the soundness analysis.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Definitions 2.2–2.3, pp. 8–9; O'Donnell, Analysis of Boolean Functions, Sec. 8.3

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- Efron–Stein calculus on `[q]_0^R` (uniform measure). -/
theorem es_facts (q R : ℕ) :
    (∀ (f : Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R),
      esComp f S y = ∑ z : Cube q R, (∏ i : Fin R,
        if i ∈ S then (((q : ℝ) + 1) * (if y i = z i then 1 else 0) - 1) / ((q : ℝ) + 1)
        else 1 / ((q : ℝ) + 1)) * f z) ∧
    (∀ (f : Cube q R → ℝ) (y : Cube q R), ∑ S : Finset (Fin R), esComp f S y = f y) ∧
    (∀ (f g : Cube q R → ℝ) (S T : Finset (Fin R)), S ≠ T →
      ∑ y : Cube q R, esComp f S y * esComp g T y = 0) ∧
    (∀ (f : Cube q R → ℝ) (S T : Finset (Fin R)),
      esComp (esComp f S) T = if T = S then esComp f S else fun _ => 0) ∧
    (∀ (f : Cube q R → ℝ) (S : Finset (Fin R)), IsJunta S (esComp f S)) ∧
    (∀ (γ : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (noiseSmooth γ f) S = fun y => (1 - γ) ^ S.card * esComp f S y) ∧
    (∀ (i : Fin R) (f : Cube q R → ℝ) (y : Cube q R),
      avgAt i f y = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∉ S), esComp f S y) ∧
    (∀ (f : Cube q R → ℝ) (d : ℕ) (i : Fin R),
      degInfluence f d i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∈ S ∧ S.card ≤ d),
        cubeExp (fun y => esComp f S y ^ 2)) ∧
    (∀ (f : Cube q R → ℝ),
      cubeExp (fun y => f y ^ 2) = ∑ S : Finset (Fin R), cubeExp (fun y => esComp f S y ^ 2)) ∧
    (∀ (f g : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (fun y => f y + g y) S = fun y => esComp f S y + esComp g S y) ∧
    (∀ (c : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (fun y => c * f y) S = fun y => c * esComp f S y) := by sorry

end NSWUGHard.MS
