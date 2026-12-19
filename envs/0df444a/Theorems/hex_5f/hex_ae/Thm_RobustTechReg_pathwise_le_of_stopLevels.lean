-- Prove2me | Theorems.hex_5f.hex_ae.Thm_RobustTechReg_pathwise_le_of_stopLevels
-- name    : RobustTechReg.pathwise_le_of_stopLevels
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:29:48.558265+00:00
-- url     : https://prove2.me/theorems/5fae9420-eb4f-5db7-a1b6-13a2cafdafe0
-- title:
--   Pathwise option property before $\bar\ell$ from stopping levels
-- statement:
--   **From stopping levels to paths, before $\bar\ell$ (transfer for Lemma 5).**
--
--   Let $L=[a,b]$ be a continuum technology space, and let $G$ be a right-continuous filtration on a finite measure space $(\Omega,\mathcal A,P)$. Let $\bar\ell$ be a $G$-stopping level. Let $\varphi$ be an extended-real process that is $G$-progressive and has lower semicontinuous paths. Suppose that for **every** $G$-stopping level $\ell$ with $\ell\le\bar\ell$ a.s.,
--   $$\varphi_{\bar\ell}\le\varphi_\ell\qquad\text{almost surely}.$$
--   Then, almost surely, the inequality holds along the whole path before $\bar\ell$:
--   $$P\big(\varphi_{\bar\ell(\omega)}(\omega)\le\varphi_l(\omega)\ \text{ for all } l\le\bar\ell(\omega)\big)=1 .$$
--
--   Lemma 5 of the paper ("Necessity of option") is stated for $G$-stopping levels $\ell\le\bar\ell$. This lemma turns it into the pathwise "option" property used in Proposition 1 and Theorem 2. For each rational $q$, apply the hypothesis to the stopping level $\min(D_q,\bar\ell)$, where $D_q$ is the début of $\{(l,\omega): l\le\bar\ell(\omega),\ \varphi_l(\omega)\le q\}$. That début is a.s. a stopping level, and its sections are closed by lower semicontinuity.
--
--   **Formalization Note** `IsStronglyProgressive` is Mathlib's progressive measurability; `IsStopLevel` and `IsRightContinuous` are the platform's notions. The hypothesis $\neg$finite selects the continuum case.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, Lemma 5 (Necessity of option), p. 58: 'φ_ℓ ≥ φ_ℓbar for any G-stopping level ℓ ≤ ℓbar almost surely'; pathwise form used for Proposition 1 / Theorem 2.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem pathwise_le_of_stopLevels {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (hinf : ¬ L.carrier.Finite)
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (P : Measure Ω) [IsFiniteMeasure P]
    (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel G ℓbar)
    (φ : L.Lvl → Ω → EReal) (hprog : IsStronglyProgressive G φ)
    (hlsc : ∀ ω, LowerSemicontinuous (fun l => φ l ω))
    (hstop : ∀ ℓ : Ω → L.Lvl, IsStopLevel G ℓ → (∀ᵐ ω ∂P, ℓ ω ≤ ℓbar ω) →
      ∀ᵐ ω ∂P, φ (ℓbar ω) ω ≤ φ (ℓ ω) ω) :
    ∀ᵐ ω ∂P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by sorry
end RobustTechReg
