-- Prove2me | Theorems.hex_9d.hex_bb.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_phiY_P1
-- name    : WeilConjectures.TraceFormula.Proj.bijective_res_phiY_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:35.239978+00:00
-- url     : https://prove2.me/theorems/9dbb929c-0b0a-5bad-8a57-2bd523723a20
-- title:
--   Restriction to the closed fibre of the projective line over a strict henselization
-- statement:
--   For $Y$ a base change of $\mathbb P^1_{\mathbb Z}$ along $W$ and a closed immersion $W'\to W$, restriction from the base change of $Y$ to the strict henselization to its closed fibre is bijective on cohomology of torsion sheaves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Proj.bijective_res_phiY_P1 {W Y W' Y' : Scheme.{0}} {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)}
    {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
    {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W}
    {g' : Y' ⟶ Y} (h : IsPullback g' f' f g) [IsClosedImmersion g]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W')
    [IsNoetherianRing (OSh (s' ≫ g))] [IsNoetherianRing (OSh s')]
    (hE : ESurj0A48 (OSh (s' ≫ g))) (hE' : ESurj0A48 (OSh s')) (n : ℕ)
    (G : SmallEtaleAbelianSheaf Y) (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective (GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) := by sorry
