-- Prove2me | Theorems.hex_73.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_frBor
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frBor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:55:47.392135+00:00
-- url     : https://prove2.me/theorems/73c214b3-1016-41ab-bb14-6b279907eefa
-- title:
--   Pullback Sections: wtf fr Bor
-- statement:
--   The Pullback Sections construction uses the wtf fr Bor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPf.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPf.lean#L96-L103

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {R : Type} [CommRing R] [Algebra c.F R]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frBor (hA : TanAddSt Xo) (z : FrPt Xo c R) (t₀ : Ix Dw → Rˣ)
    (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R)
    (hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩)) (hlow : ∀ τ i j, i < j → M τ i j = 0) :
    FrBor t₀ z (wtf_borPt hA z t₀ M hd hlow) := by sorry
