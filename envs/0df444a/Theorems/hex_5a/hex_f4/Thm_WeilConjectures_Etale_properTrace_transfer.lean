-- Prove2me | Theorems.hex_5a.hex_f4.Thm_WeilConjectures_Etale_properTrace_transfer
-- name    : WeilConjectures.Etale.properTrace_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T08:29:55.657845+00:00
-- url     : https://prove2.me/theorems/5af4deae-9791-55b7-8636-5709e8694ce2
-- title:
--   Condition (Var 3) for the constructed trace family
-- statement:
--   For $g:X\to\mathrm{Spec}K$ proper locally projective of dimension $d$ over an algebraically closed field and a finite flat $f$ with $gf=g$, the constructed top traces satisfy $\mathrm{Tr}_{gf}=\mathrm{Tr}_g\circ R^{2d}g_!(\mathrm{Tr}_f)$ on $H^{2d}(X,\Lambda_\nu)$ (condition (Var 3), $e=0$).
--   `properTopLevels` are the top-degree trace maps $H^{2d}(X,\Lambda_\nu)\to\Lambda_\nu$ obtained from the generator traces of a proper locally projective $g:X\to\mathrm{Spec}K$ of dimension $d$ over an algebraically closed field.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, (Var 3), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Mathlib
import Definitions.hex_f7.hex_9e.Def_WeilConjectures_PoincareDuality_ProperTopTraceHeavy

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.properTrace_transfer (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (f : X ⟶ X)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g)
    (d : ℕ) [SmoothOfRelativeDimension d g]
    (ν : ℕ) (z : SmallEtaleCohomology X (const X (Lam.{0} ℓ ν)) (2 * d)) :
    (properTopLevels ℓ hℓ g hproj d).1.app ν z =
      (properTopLevels ℓ hℓ g hproj d).1.app ν
        (transferH f (finiteFlatTrace f) (Lam.{0} ℓ ν) (2 * d) z) := by sorry
