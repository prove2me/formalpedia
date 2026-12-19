-- Prove2me | Theorems.hex_ce.hex_81.Thm_RobustTechReg_reveal_rightCont
-- name    : RobustTechReg.reveal_rightCont
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:34:54.145472+00:00
-- url     : https://prove2.me/theorems/ce81f769-b8a4-5953-8938-18425edc2e83
-- title:
--   Revealing an event at a level preserves right-continuity
-- statement:
--   **Revealing an event at a level preserves right-continuity.**
--
--   Let $G=(G_l)_{l\in L}$ be a right-continuous filtration indexed by a technology space $L$. Let $\tau:\Omega\to L$ be a random level and $C\subseteq\Omega$ an event. Let $F=(F_l)_{l\in L}$ be the filtration that coincides with $G$ before the event is revealed and additionally knows $C$ afterwards. Precisely, $B\in F_l$ if and only if there are $B_1,B_2\in G_l$ with
--   $$B=\big(K_l\cap B_1\big)\cup\big(K_l^{c}\cap B_2\big),\qquad K_l=C\cap\{\tau\le l\}.$$
--   Then $F$ is right-continuous.
--
--   In the paper, such filtrations are the agent learning processes used to break dual robustness. The proof of Lemma 5 uses $\mathcal F^\epsilon_l$, "same information before $\ell_0$" and "observe $Z^\epsilon$ after $\ell_0$". Learning processes must be right-continuous (condition (R), Section 2.2), and for a finite technology space this is automatic. The present lemma supplies it for a continuum $L$.
--
--   **Formalization Note** No measurability of $\tau$ or $C$ is needed: the witnesses $B_1,B_2$ at $l$ are obtained as $\limsup$ of the witnesses at levels $j_n\downarrow l$. These agree with $B$ eventually, because $K_{j_n}\downarrow K_l$.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2: Section 2.2 p. 9 (learning processes are right-continuous filtrations, condition (R)); Appendix, proof of Lemma 5, Step 1, p. 58 (construction of F^ε revealing Z^ε after ℓ0).

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem reveal_rightCont {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (τ : Ω → L.Lvl) (C : Set Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (hF : ∀ (l : L.Lvl) (B : Set Ω), MeasurableSet[F l] B ↔
      ∃ B1 B2 : Set Ω, MeasurableSet[G l] B1 ∧ MeasurableSet[G l] B2 ∧
        ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2))) :
    IsRightContinuous F := by sorry
end RobustTechReg
