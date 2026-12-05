-- Prove2me | Theorems.hex_83.hex_82.Thm_StochKolmogorov_Extinct_exists_not_mem_supp
-- name    : StochKolmogorov.Extinct.exists_not_mem_supp
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T06:54:27.879953+00:00
-- url     : https://prove2.me/theorems/8382d48e-4737-59d1-9f1a-7ce086b21999
-- title:
--   An ergodic boundary measure misses a coordinate
-- statement:
--   Under Assumption 1.1, if $\mu$ is an ergodic invariant probability measure of $X$ with $\mu(\mathbb{R}^{n,\circ}_+)=0$, then some coordinate $i$ is not in $I_\mu$, the set of coordinates that are not $\mu$-almost surely zero. Proof idea: the faces $\{x: x_i>0 \iff i\in I\}$ are invariant (Lemma 3.1), so an extremal invariant measure lives on a single face, which is not the interior. The source uses this when it writes $\operatorname{supp}(\mu)=\mathbb{R}^{\mu}_+$ for ergodic $\mu$ (p. 5).
-- source:
--   Hening and Nguyen, arXiv:1704.06984v1, Section 1.1, p. 5, and Lemma 3.1, p. 14

import Mathlib
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace StochKolmogorov.Extinct

open EthierKurtz

theorem exists_not_mem_supp {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (mu : Measure (SDEState n)) (hmu : mu ∈ bdryErgodic P X) :
    ∃ i : Fin n, i ∉ supp mu := by sorry

end StochKolmogorov.Extinct
