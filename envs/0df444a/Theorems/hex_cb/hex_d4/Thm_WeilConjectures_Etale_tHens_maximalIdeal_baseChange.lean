-- Prove2me | Theorems.hex_cb.hex_d4.Thm_WeilConjectures_Etale_tHens_maximalIdeal_baseChange
-- name    : WeilConjectures.Etale.tHens_maximalIdeal_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.493155+00:00
-- url     : https://prove2.me/theorems/cbd42250-6eb2-5ee1-8b23-c09e69adc428
-- title:
--   $A\{t\}\otimes_AC\cong C\{t\}$ for $C$ finite local over a henselian $A$
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Let $A$ be a henselian local ring and $C$ a finite local $A$-algebra. Then $A\{t\}\otimes_AC\cong C\{t\}$ (henselizations at the maximal ideals) as rings.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.2 and its proof, pp. 59–59 (PDF pp. 64–64). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.4 (tag 04GH), p. 414. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHens_maximalIdeal_baseChange
    (A C : Type) [ringA : CommRing A] [henselA : HenselianLocalRing A]
    [ringC : CommRing C] [localC : IsLocalRing C] [algAC : Algebra A C]
    [finiteC : Module.Finite A C] :
    letI algATH : Algebra A (THens A (maximalIdeal A)) :=
      (tBase A (maximalIdeal A)).toAlgebra
    Nonempty (THens A (maximalIdeal A) ⊗[A] C ≃+* THens C (maximalIdeal C)) := by sorry
