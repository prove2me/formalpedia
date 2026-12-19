-- Prove2me | Theorems.hex_b5.hex_6d.Thm_RobustTechReg_pathwise_of_stopLevels
-- name    : RobustTechReg.pathwise_of_stopLevels
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:24:36.338496+00:00
-- url     : https://prove2.me/theorems/b56db36e-be62-5ffd-945b-57192a1d31f6
-- title:
--   Pathwise infinite transfer beyond $\bar\ell$ from stopping levels
-- statement:
--   **From stopping levels to paths (the $\hat\ell$ argument of Corollary 1).**
--
--   Let $L=[a,b]$ be a continuum technology space, and let $G=(G_l)_{l\in L}$ be a right-continuous filtration on a finite measure space $(\Omega,\mathcal A,P)$. Let $\bar\ell$ be a $G$-stopping level. Let $\varphi=(\varphi_l)_{l\in L}$ be an extended-real process that is progressively measurable with respect to $G$ and whose paths $l\mapsto\varphi_l(\omega)$ are lower semicontinuous. Suppose that for **every** $G$-stopping level $s$,
--   $$\varphi_s=+\infty\quad\text{almost surely on }\{s>\bar\ell\}.$$
--   Then, almost surely, the whole path is infinite beyond $\bar\ell$:
--   $$P\big(\varphi_l(\omega)=+\infty\ \text{ for all } l>\bar\ell(\omega)\big)=1 .$$
--
--   This is the step on pp. 57–58 of the paper. There the statement for $G$-adapted levels is transferred to all levels by considering $\hat\ell=\inf\{l>\bar\ell:\varphi_l<+\infty\}\wedge\bar L$ and "notic[ing] that this is $G$-adapted". Since $\varphi$ is only lower semicontinuous, the infimum need not be attained. The rigorous version therefore uses the débuts of $\{(l,\omega): l\ge\bar\ell(\omega)+\frac1{k+1},\ \varphi_l(\omega)\le c\}$ for $c,k\in\mathbb N$, whose sections are closed. Each such début is almost surely equal to a $G$-stopping level, by the début theorem up to null sets.
--
--   **Formalization Note** `IsStronglyProgressive` is Mathlib's progressive measurability; `IsStopLevel` and `IsRightContinuous` are the platform's notions for level-indexed filtrations. The hypothesis $\neg$finite selects the continuum case $L=[a,b]$ of a technology space.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, discussion before Corollary 1, pp. 57-58 (definition of ˆℓ := inf{l > ℓbar : φ_l < +∞} ∧ L and 'notice that this is G-adapted').

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem pathwise_of_stopLevels {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel G ℓbar)
    (φ : L.Lvl → Ω → EReal) (hprog : IsStronglyProgressive G φ)
    (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (hstop : ∀ s : Ω → L.Lvl, IsStopLevel G s → ∀ᵐ ω ∂P, ℓbar ω < s ω → φ (s ω) ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by sorry
end RobustTechReg
