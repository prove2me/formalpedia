-- Prove2me | Theorems.hex_d9.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_bcPmE_fst
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_bcPmE_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:07:49.704796+00:00
-- url     : https://prove2.me/theorems/d96c70cd-5493-588b-9bfe-8b5be1ad9c0a
-- title:
--   Pullback Sections: wtf A bc Pm E fst
-- statement:
--   The Pullback Sections construction uses the wtf A bc Pm E fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L262-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPfA.lean#L262-L268

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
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
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_bcPmE_fst {T : Type} [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) (x' : Sp T ⟶ Xo.X)
    (h : spMap ψ ≫ x = x') :
    wtfA_bcPmE ψ x x' h ≫ (fst (Over.mk x) Xo.univ.t.G).left =
      (fst (Over.mk x') Xo.univ.t.G).left ≫ spMap ψ := by sorry
