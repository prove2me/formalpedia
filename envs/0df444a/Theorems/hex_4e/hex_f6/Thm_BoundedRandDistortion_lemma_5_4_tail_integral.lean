-- Prove2me | Theorems.hex_4e.hex_f6.Thm_BoundedRandDistortion_lemma_5_4_tail_integral
-- name    : BoundedRandDistortion.lemma_5_4_tail_integral
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:39.861551+00:00
-- url     : https://prove2.me/theorems/4ef67154-5585-5082-898e-8755a193509d
-- title:
--   Lemma 5.4 — the tail integral of $\ell$ beyond $\tau$ is at most $4\varepsilon R$
-- statement:
--   Let $\varepsilon\ge0$ and let $D$ be an $\varepsilon^2$-RepApx Maximal Lottery. For every biased metric: $\int_\tau^\infty\ell(D,t)\,dt\le4\varepsilon R$.
--
--   Differences from the source:
--   - generalization: Section 5 assumes ε < 1/√10 → only 0 ≤ ε; reason: the proof uses only P(I_τ^c) ≤ ε and Theorem 4.1; it specialises to ε < 1/√10
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Lemma 5.4, p. 24 (PDF 26)

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 5.4 (PDF p. 26). For `ε ≥ 0`, an `ε²`-RepApx Maximal Lottery `D` and any biased
metric: `∫_τ^∞ ℓ(D, t) dt ≤ 4εR`. -/
theorem lemma_5_4_tail_integral {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (ε : ℝ) (hε0 : 0 ≤ ε) (D : C → ℝ)
    (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    ∫ t in Set.Ioi (tau B D ε), ell E B D t ≤ 4 * ε * Rint E B := by sorry

end BoundedRandDistortion
