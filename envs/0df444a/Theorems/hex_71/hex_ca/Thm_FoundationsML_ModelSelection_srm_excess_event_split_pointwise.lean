-- Prove2me | Theorems.hex_71.hex_ca.Thm_FoundationsML_ModelSelection_srm_excess_event_split_pointwise
-- name    : FoundationsML.ModelSelection.srm_excess_event_split_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:02:01.761053+00:00
-- url     : https://prove2.me/theorems/71ca02a6-9807-519c-8cf3-6b3d37247e50
-- title:
--   SRM event split: $R(h^{SRM})-R(h)-2\mathfrak R_m-\sqrt{\log k(h)/m}>\epsilon\Rightarrow$ one of two $\epsilon/2$ events
-- statement:
--   The pointwise event split in the proof of the SRM learning guarantee (Theorem 4.2).
--
--   Fix a sample $S$ and a hypothesis $h\in H$, with least index $k(h)$, empirical error $\widehat R_S(h)$, generalization error $R(h)$ and Rademacher complexity $\mathfrak R_m(H_{k(h)})$. Let $h_S^{SRM}$ be the SRM solution, with objective value $F_{k(h_S^{SRM})}(h_S^{SRM})$, where $F_k(g)=\widehat R_S(g)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$. By the definition of $h_S^{SRM}$,
--   $$F_{k(h_S^{SRM})}(h_S^{SRM})\le F_{k(h)}(h)=\widehat R_S(h)+\mathfrak R_m(H_{k(h)})+\sqrt{\tfrac{\log k(h)}m}.$$
--   Then for every $\epsilon\in\mathbb R$, if
--   $$R(h_S^{SRM})-R(h)-2\mathfrak R_m(H_{k(h)})-\sqrt{\tfrac{\log k(h)}m}>\epsilon,$$
--   then
--   $$R(h_S^{SRM})-F_{k(h_S^{SRM})}(h_S^{SRM})>\frac\epsilon2\qquad\text{or}\qquad\widehat R_S(h)-R(h)-\mathfrak R_m(H_{k(h)})>\frac\epsilon2.$$
--
--   This is the deterministic content of the two inequalities in the proof of Theorem 4.2 that combine $\mathbb P[X_1+X_2>\epsilon]\le\mathbb P[X_1>\frac\epsilon2]+\mathbb P[X_2>\frac\epsilon2]$ with $F_{k(h_S^{SRM})}(h_S^{SRM})\le F_{k(h)}(h)$. The first event is controlled by (4.5) and the second by the one-sided Rademacher bound for the fixed $h$.
--
--   **Formalization Note.** All quantities are abstract real numbers for a fixed sample. The statement is the pointwise inclusion of events, so it needs no measurability.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, pp. 66-67 (paragraph 'Next, for any two random variables X1 and X2 ...' and the following display)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The pointwise event inclusion in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, pp. 66-67): writing
`Fsrm = F_{k(h_SRM)}(h_SRM)`, `Rsrm = R(h_SRM)`, `Rh = R(h)`, `Remph = R̂_S(h)`,
`Radh = R_m(H_{k(h)})` and `kh = k(h)`, the SRM minimality
`F_{k(h_SRM)}(h_SRM) ≤ F_{k(h)}(h) = R̂_S(h) + R_m(H_{k(h)}) + √(log k(h)/m)` implies
`{R(h_SRM) − R(h) − 2R_m(H_{k(h)}) − √(log k(h)/m) > ε} ⊆
 {R(h_SRM) − F_{k(h_SRM)}(h_SRM) > ε/2} ∪ {R̂_S(h) − R(h) − R_m(H_{k(h)}) > ε/2}`. -/
theorem srm_excess_event_split_pointwise (m : ℕ) (Rsrm Fsrm Rh Remph Radh : ℝ) (kh : ℕ)
    (hF : Fsrm ≤ Remph + Radh + Real.sqrt (Real.log kh / m)) (ε : ℝ)
    (hgt : Rsrm - Rh - 2 * Radh - Real.sqrt (Real.log kh / m) > ε) :
    Rsrm - Fsrm > ε / 2 ∨ Remph - Rh - Radh > ε / 2 := by sorry

end FoundationsML.ModelSelection
