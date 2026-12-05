-- Prove2me | Theorems.hex_5a.hex_fb.Thm_WeilConjectures_PoincareDuality_traceDuality_of_goodEpis
-- name    : WeilConjectures.PoincareDuality.traceDuality_of_goodEpis
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:46.570455+00:00
-- url     : https://prove2.me/theorems/5afb7234-0a51-568b-9fb5-f39a515da21b
-- title:
--   Trace duality by resolution
-- statement:
--   `dualMap F r s` is the pairing map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$ for $r+s=2d$, built from the trace. Let $P$ be a class of sheaves on $U$ such that each $F$ in $P$ is a quotient of some $M$ satisfying trace duality, with kernel in $P$, and $H^{2d+1}(X,j_!F)=0$ for $F$ in $P$. Then trace duality holds for every $F$ in $P$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.15, p. 145 (PDF p. 161): a natural transformation of δ-functors which is an isomorphism on a class of objects with enough epimorphisms is an isomorphism. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)
set_option maxHeartbeats 400000

theorem WeilConjectures.PoincareDuality.traceDuality_of_goodEpis (P : SmallEtaleAbelianSheaf (openCompl i).toScheme → Prop)
    (hres : ∀ F, P F → ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F),
      Epi p ∧ TraceDuality ℓ i d Tr M ∧ P (kernel p))
    (hvan : ∀ F, P F →
      Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) (2 * d + 1))) :
    ∀ F, P F → TraceDuality ℓ i d Tr F := by sorry
