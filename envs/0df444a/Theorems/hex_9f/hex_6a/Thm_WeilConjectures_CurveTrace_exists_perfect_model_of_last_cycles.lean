-- Prove2me | Theorems.hex_9f.hex_6a.Thm_WeilConjectures_CurveTrace_exists_perfect_model_of_last_cycles
-- name    : WeilConjectures.CurveTrace.exists_perfect_model_of_last_cycles
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:00.372677+00:00
-- url     : https://prove2.me/theorems/9f6ab4ab-ea05-57a7-832c-ffca1609da76
-- title:
--   A perfect model from injective terms and injective top cycles
-- statement:
--   Let $G$ be a finite group, $n\ne0$, and $K$ a complex of injective $\mathbb Z/n[G]$-modules (universe $1$) in degrees $0$ to $2$, with injective $2$-cycles and finite cohomology. There is a complex $P$ of finite projective modules, zero outside degrees $0,1,2$, with a quasi-isomorphism $P\to K$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 03TO): over a left Noetherian ring, perfect means finite Tor-dimension with finite cohomology, p. 11. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
  [K.IsStrictlyGE 0] [K.IsLE 2]

theorem WeilConjectures.CurveTrace.exists_perfect_model_of_last_cycles
    (hinj : ∀ i, Injective (K.X i))
    (hcycles : Module.Injective (MonoidAlgebra (ZMod n) G) (LinearMap.ker (K.d 2 3).hom))
    (hfinite : ∀ q : ℕ, Finite (K.homology (q : ℤ))) :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (f : P ⟶ K), QuasiIso f ∧ (∀ i, Finite (P.X i)) ∧
        (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
          (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by sorry
