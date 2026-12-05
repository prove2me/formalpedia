-- Prove2me | Theorems.hex_87.hex_da.Thm_WeilConjectures_PoincareDuality_TraceFK_properTopLevels_readback
-- name    : WeilConjectures.PoincareDuality.TraceFK.properTopLevels_readback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T08:12:21.145211+00:00
-- url     : https://prove2.me/theorems/87da6ca6-2aad-5151-8c54-9cf6aa59c63a
-- title:
--   Reading the top trace levels through the generator trace of the identity
-- statement:
--   The top trace of $g$ at level $\nu$ is the identification $H^{2d}(X,\Lambda_\nu)\cong R^{2d}g_*\Lambda_\nu$ followed by the generator trace of the identity open set.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_9e.Def_WeilConjectures_PoincareDuality_ProperTopTraceHeavy

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality

theorem WeilConjectures.PoincareDuality.TraceFK.properTopLevels_readback (ℓ : ℕ) [hprime : Fact ℓ.Prime]
    {K : Type} [hK : Field K] [hclosed : IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K))
    [hproper : IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [hsmooth : SmoothOfRelativeDimension d g] (ν : ℕ) :
    letI hidentity : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by
      simpa only [Category.id_comp] using hsmooth
    (properTopLevels ℓ hℓ g hproj d).1.app ν =
      (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫
        (generatorTraces ℓ hℓ (𝟙 X) g hproj d).tr (𝟙 X) ν := by sorry
