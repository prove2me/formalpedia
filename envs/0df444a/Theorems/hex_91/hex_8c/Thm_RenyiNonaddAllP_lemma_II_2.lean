-- Prove2me | Theorems.hex_91.hex_8c.Thm_RenyiNonaddAllP_lemma_II_2
-- name    : RenyiNonaddAllP.lemma_II_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:16.670611+00:00
-- url     : https://prove2.me/theorems/918c2463-0d64-5a18-9ac3-a7fac4ff1466
-- title:
--   Lemma II.2: $\operatorname{rank}\operatorname{Tr}_BP=\min\{n,kd\}$ a.s.; $\operatorname{Tr}_BP>0$ a.s. iff $n\le kd$
-- statement:
--   Let $n,k,d\in\mathbb N$ with $1\le d\le nk$ and let $P$ be a Haar-random projection of rank $d$ on $\mathbb C^n\otimes\mathbb C^k$. Then $\operatorname{rank}(\operatorname{Tr}_BP)=\min\{n,kd\}$ almost surely, and $\operatorname{Tr}_BP>0$ almost surely if and only if $n\le kd$.
--
--   Differences from the source:
--   - encoding: P a Haar-random projection of rank d (P = U P₀ U*) → IsHaarProjection μ d P: P measurable with law the push-forward of normalized Haar measure under U ↦ U P₀ U* for some rank-d projection P₀; reason: the law of U P₀ U* does not depend on P₀
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma II.2, p. 6 (PDF 6)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma II.2** (Full local support of a Haar-random subspace; arXiv:2607.15210v2, p. 6). Let
`1 ≤ d ≤ nk` and `P` a Haar-random projection of rank `d` on `ℂⁿ ⊗ ℂᵏ`. Then
`rank(Tr_B P) = min{n, kd}` almost surely, and `Tr_B P > 0` almost surely iff `n ≤ kd`. -/
theorem lemma_II_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ n * k)
    (P : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (hP : IsHaarProjection μ d P) :
    (∀ᵐ ω ∂μ, (SuperaddPerm.ptrace2 (P ω)).rank = min n (k * d)) ∧
      ((∀ᵐ ω ∂μ, (SuperaddPerm.ptrace2 (P ω)).PosDef) ↔ n ≤ k * d) := by sorry

end RenyiNonaddAllP
