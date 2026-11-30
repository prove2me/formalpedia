-- Prove2me | Theorems.hex_76.hex_af.Thm_PriceCapacities_LowerBound_lemma_11_3_general
-- name    : PriceCapacities.LowerBound.lemma_11_3_general
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T12:41:56.370399+00:00
-- url     : https://prove2.me/theorems/76afe062-bc27-5e7f-b3ab-2af16db8e6e5
-- title:
--   Lemma 11.3 and Section 11.4.1 — one-cell hardness for all real powers
-- statement:
--   For each real $z\ge1$, there are constants depending only on $z$ such that in every sufficiently large even dimension $d$, one can choose rational masses between one and two on the $N=2^{d-1}$ antipodal sign pairs. For every admissible radius $R$, perturbation $0<\delta\le \kappa/d$, squared-distance level $2R^2\le A\le4R^2$, and integer $J\ge1$, these masses force mean absolute response error exceeding $\alpha R\delta A^{\alpha-1}\sqrt{N}/(100d^3)$ for every weighted sum of at most $\lfloor N/(100d\log(CJNd/\delta))\rfloor$ admissible kernels of total weight at most $4JN$, where $\alpha=z/2$. The masses are chosen before the representative list.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Section 11. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem lemma_11_3_general : ∀ z : ℝ, 1 ≤ z → ∃ c₀ κ C ell₀ : ℝ,
    0 < c₀ ∧ c₀ < 1 / 64 ∧ 0 < κ ∧ 2 ≤ C ∧ 4 ≤ ell₀ ∧
    ∃ d₀ : ℕ, 8 ≤ d₀ ∧ ∀ r : ℕ, Even (r + 1) → d₀ ≤ r + 1 →
    ∀ ell δ A : ℝ, ell₀ ≤ ell → 0 < δ → δ ≤ κ / (r + 1 : ℕ) →
    2 * ell ^ 2 ≤ A → A ≤ 4 * ell ^ 2 → ∀ J : ℕ, 1 ≤ J →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧
      CellHardness r (z / 2) ell c₀ (4 * J * Fintype.card (PatternIndex r))
        (cellForcedError r (z / 2) ell δ A) (cellThreshold C J r δ)
        (cellTarget r (z / 2) ell δ A w) := by sorry

end PriceCapacities.LowerBound
