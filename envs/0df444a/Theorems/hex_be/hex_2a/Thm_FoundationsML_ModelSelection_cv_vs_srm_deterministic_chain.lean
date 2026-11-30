-- Prove2me | Theorems.hex_be.hex_2a.Thm_FoundationsML_ModelSelection_cv_vs_srm_deterministic_chain
-- name    : FoundationsML.ModelSelection.cv_vs_srm_deterministic_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:44.90759+00:00
-- url     : https://prove2.me/theorems/be2a4028-4ca8-542b-aeef-ba49a0642033
-- title:
--   Thm 4.4 chain: $R(h^{CV})-R(h^{SRM})\le2\sqrt{\log\max(k_{CV},k_{SRM})/(\alpha m)}+2\epsilon$
-- statement:
--   The deterministic chain in the proof of Theorem 4.4 (cross-validation versus SRM).
--
--   Let $(h_{S_1,k})_{k\ge1}$ be the ERM solutions on the training part $S_1$, with generalization errors $R(k)=R(h_{S_1,k})$ and validation errors $V(k)=\widehat R_{S_2}(h_{S_1,k})$ on the validation sample $S_2$ of size $\alpha m$ ($\alpha>0$, $m\ge1$). Let $k_{CV}\ge1$ be the index selected by cross-validation and $k_{SRM}\ge1$ the index with $h^{SRM}_{S_1}=h_{S_1,k_{SRM}}$. Assume:
--
--   1. CV minimality: $V(k_{CV})\le V(k_{SRM})$;
--   2. the deviation bounds of Proposition 4.3 at the two indices, for some $\epsilon$:
--   $$R(k_{CV})-V(k_{CV})\le\epsilon+\sqrt{\tfrac{\log k_{CV}}{\alpha m}},\qquad V(k_{SRM})-R(k_{SRM})\le\epsilon+\sqrt{\tfrac{\log k_{SRM}}{\alpha m}}.$$
--
--   Then
--   $$R(h^{CV}_S)-R(h^{SRM}_{S_1})\le2\sqrt{\frac{\log\max(k_{CV},k_{SRM})}{\alpha m}}+2\epsilon.$$
--
--   This is the chain $R(h^{CV}_S)\le\widehat R_{S_2}(h^{CV}_S)+\dots\le\widehat R_{S_2}(h^{SRM}_{S_1})+\dots\le R(h^{SRM}_{S_1})+\dots$ in the proof of Theorem 4.4. With $\epsilon=\sqrt{\log(4/\delta)/(2\alpha m)}$ from Proposition 4.3, it gives the bound of Theorem 4.4.
--
--   **Formalization Note.** The errors are abstract real sequences indexed by the class index $k$. The statement is pointwise (for a fixed pair of samples), so it requires no measurability.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, proof of Theorem 4.4, pp. 69-70 (displayed chain of four inequalities)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The deterministic chain of inequalities in the proof of Theorem 4.4 (cross-validation versus
SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
pp. 69-70). For the candidates `h_{S₁,k}` (ERM solutions on `S₁`), write `R k` for their
generalization errors and `V k = R̂_{S₂}(h_{S₁,k})` for their validation errors. If CV selects
`k_CV` minimizing `V`, SRM on `S₁` returns `h_{S₁,k_SRM}`, and the deviation bounds of
Proposition 4.3 hold at both indices, then
`R(h_CV) − R(h_SRM) ≤ 2 √(log max(k_CV, k_SRM)/(αm)) + 2ε`. -/
theorem cv_vs_srm_deterministic_chain (R V : ℕ → ℝ) (α ε : ℝ) (m kCV kSRM : ℕ) (hα : 0 < α) (hm : 0 < m)
    (hkCV : 1 ≤ kCV) (hkSRM : 1 ≤ kSRM)
    (hmin : V kCV ≤ V kSRM)
    (hdevCV : R kCV - V kCV ≤ ε + Real.sqrt (Real.log kCV / (α * m)))
    (hdevSRM : V kSRM - R kSRM ≤ ε + Real.sqrt (Real.log kSRM / (α * m))) :
    R kCV - R kSRM ≤
      2 * Real.sqrt (Real.log (max kCV kSRM : ℕ) / (α * m)) + 2 * ε := by sorry

end FoundationsML.ModelSelection
