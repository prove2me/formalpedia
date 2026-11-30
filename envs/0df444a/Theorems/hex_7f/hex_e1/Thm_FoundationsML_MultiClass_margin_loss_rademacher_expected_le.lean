-- Prove2me | Theorems.hex_7f.hex_e1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_expected_le
-- name    : FoundationsML.MultiClass.margin_loss_rademacher_expected_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:45.139918+00:00
-- url     : https://prove2.me/theorems/7fe11b9d-a968-571c-99c8-a29d2d54d977
-- title:
--   $\mathfrak R_m(\Phi_\rho\circ\widetilde H)\le\frac{2k}{\rho}\mathfrak R_m(\Pi_1(H))$
-- statement:
--   This is the expected (distribution-level) form of the Rademacher estimate in the proof of the multi-class margin bound (Theorem 9.2).
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, let $D$ be a probability distribution on $\mathcal X$, let $H$ be a bounded family of scoring functions $h:\mathcal X\times\mathcal Y\to\mathbb R$, let $f:\mathcal X\to\mathcal Y$ be the target labeling, $\rho>0$ and $m\ge1$. Assume that the empirical Rademacher complexity $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$ is a measurable function of the sample $S\in\mathcal X^m$. Then the Rademacher complexity of the margin-loss class satisfies
--   $$
--   \mathfrak R_m\Bigl(\bigl\{x\mapsto\Phi_\rho(\rho_h(x,f(x))):h\in H\bigr\}\Bigr)\le\frac{2k}{\rho}\,\mathfrak R_m(\Pi_1(H)),
--   $$
--   where $\mathfrak R_m(G)=\mathbb E_{S\sim D^m}\bigl[\widehat{\mathfrak R}_S(G)\bigr]$.
--
--   In the book this is the combination of "Talagrand's lemma yields $\mathfrak R_m(\widetilde{\mathcal H})\le\frac1\rho\mathfrak R_m(\widetilde H)$" with "$\mathfrak R_m(\widetilde H)\le 2k\,\mathfrak R_m(\Pi_1(H))$". Inserted into the general Rademacher bound with constant $2$, it gives the term $\frac{4k}{\rho}\mathfrak R_m(\Pi_1(H))$ of (9.10).
--
--   **Formalization Note.** $\mathfrak R_m$ is the platform's `RademacherComplexity` (a Bochner integral of `EmpiricalRademacherComplexity` over the product measure). No measurability of the left-hand integrand is assumed: if it is not integrable, its integral is $0$ by convention, and the inequality still holds because the right-hand side is nonnegative.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, pp. 217-218 (PDF pp. 234-235), proof of Theorem 9.2: 'Talagrand's lemma (lemma 5.7) yields R_m(H~) <= (1/rho) R_m(H~)' and 'it suffices to show that R_m(H~) <= 2k R_m(Pi_1(H))'.

import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open MeasureTheory

namespace FoundationsML.MultiClass
theorem margin_loss_rademacher_expected_le {X : Type*} [MeasurableSpace X]
    (D : Measure X) [IsProbabilityMeasure D] (k : ℕ) (hk : 2 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S)) :
    RademacherComplexity D
        {g : X → ℝ | ∃ h ∈ H, g = fun x => MarginLossFunction ρ (MarginFunction h x (f x))} m ≤
      (2 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m := by sorry

end FoundationsML.MultiClass
