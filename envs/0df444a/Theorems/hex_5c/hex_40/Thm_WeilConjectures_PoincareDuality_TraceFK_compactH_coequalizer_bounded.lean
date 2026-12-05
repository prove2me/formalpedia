-- Prove2me | Theorems.hex_5c.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_coequalizer_bounded
-- name    : WeilConjectures.PoincareDuality.TraceFK.compactH_coequalizer_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:14.43254+00:00
-- url     : https://prove2.me/theorems/5c4031e5-ce1a-5545-aef0-1a354ceb4e98
-- title:
--   Top compactly supported cohomology preserves coequalizers
-- statement:
--   For $\ell$-power torsion sheaves $F$, $G$ on $U$ and a coequalizer of $a,b:F\to G$, applying $H^{2d}_c(U,-)$ gives a coequalizer.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Preadditive
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Spec (.of K)) [IsProper p] (hproj : TraceFormula.Additivity.LocallyProjective K p)
  (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
include hℓ p hproj

theorem WeilConjectures.PoincareDuality.TraceFK.compactH_coequalizer_bounded {F G : SmallEtaleAbelianSheaf U} {a b : F ⟶ G}
    (c : Cofork a b) (hc : IsColimit c)
    (N : ℕ) (hFν : ℓ ^ N • 𝟙 F = 0) (hGν : ℓ ^ N • 𝟙 G = 0) :
    Nonempty (IsColimit (Cofork.ofπ ((compactH j (2 * d)).map c.π)
      (by rw [← Functor.map_comp, ← Functor.map_comp, c.condition] :
        (compactH j (2 * d)).map a ≫ (compactH j (2 * d)).map c.π =
          (compactH j (2 * d)).map b ≫ (compactH j (2 * d)).map c.π))) := by sorry
