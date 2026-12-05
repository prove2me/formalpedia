-- Prove2me | Theorems.hex_ca.hex_1c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_formallyEtale_away_of_fibre
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_formallyEtale_away_of_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:35.317966+00:00
-- url     : https://prove2.me/theorems/ca1cca40-2940-56de-ac67-e189ccb6b0c1
-- title:
--   Étaleness at a fibre spreads to a neighbourhood
-- statement:
--   Let $C$ be finitely presented and integral over $R$, $p$ a prime of $R$ such that $C$ is étale at every prime over $p$, and $t\notin p$. There is $s\notin p$ in the radical of $(t)$ with $C_s$ formally étale over $R$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_formallyEtale_away_of_fibre {R C : Type u} [CommRing R] [CommRing C]
    [Algebra R C] [Algebra.FinitePresentation R C] [Algebra.IsIntegral R C] (p : Ideal R)
    [p.IsPrime]
    (h : ∀ (P : Ideal C) [P.IsPrime], P.comap (algebraMap R C) = p → Algebra.IsEtaleAt R P)
    (t : R) (ht : t ∉ p) :
    ∃ s ∉ p, Algebra.FormallyEtale R (Localization.Away (algebraMap R C s)) ∧
      s ∈ (Ideal.span {t}).radical := by sorry
