-- Prove2me | Theorems.hex_a0.hex_ea.Thm_RobustTechReg_debut_ae_measurableSet
-- name    : RobustTechReg.debut_ae_measurableSet
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:18:08.149066+00:00
-- url     : https://prove2.me/theorems/a0eaed55-4f09-5dad-ace8-fbfe2e7bdc3e
-- title:
--   Début theorem up to null sets (no completeness)
-- statement:
--   **Début theorem without completeness (up to null sets).**
--
--   Let $\iota$ be a Polish, conditionally complete linear order with its order topology and Borel $\sigma$-algebra. Let $(\Omega,\mathcal A,P)$ be a finite measure space, and let $F=(F_t)_{t\in\iota}$ be a right-continuous filtration ($F_{t+}\subseteq F_t$). The filtration need **not** be complete. Let $E\subseteq\iota\times\Omega$ be progressively measurable with respect to $F$, and let
--   $$D^n_E(\omega)=\inf\{t\ge n:\ (t,\omega)\in E\}\in\iota\cup\{\top\}$$
--   be its début after $n\in\iota$. Then for every $t\in\iota$ the event $\{D^n_E\le t\}$ coincides $P$-almost surely with an event of $F_t$:
--   $$\exists\,B\in F_t:\qquad \{\omega:\ D^n_E(\omega)\le t\}=B\quad P\text{-a.s.}$$
--
--   So the début is a stopping time for the usual augmentation of $F$. Combined with an a.s.-modification lemma, this yields a genuine $F$-stopping time that is a.s. equal to the début. The Robust Technology Regulation paper uses this in the proof of Corollary 1 (p. 58): the first level after $\bar\ell$ at which the option value becomes finite must be a stopping level. Its filtration $G$ is right-continuous but not assumed complete.
--
--   **Formalization Note** `debut` and `ProgMeasurableSet` are the platform definitions from the début-theorem library (`MeasureTheory.isStoppingTime_debut`), which assumes a complete filtration. Here completeness is removed by passing to the completion type `NullMeasurableSpace Ω P`.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, proof of Corollary 1 (p. 58: the first level after the stopping level at which the option value is finite is a stopping level); début theorem: He, Wang & Yan, Semimartingale Theory and Stochastic Calculus (1992), Thm 4.30 / Dellacherie–Meyer IV.50, here without the completeness assumption via augmentation.

import Mathlib
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem debut_ae_measurableSet {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace ι]
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [PolishSpace ι] [BorelSpace ι]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ι mΩ) [F.IsRightContinuous]
    (E : Set (ι × Ω)) (hE : ProgMeasurableSet E F) (n t : ι) :
    ∃ B : Set Ω, MeasurableSet[F t] B ∧ {ω | debut E n ω ≤ t} =ᵐ[P] B := by sorry
end RobustTechReg
