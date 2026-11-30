-- Prove2me | Theorems.hex_cc.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_bcPtR
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_bcPtR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:19:01.524134+00:00
-- url     : https://prove2.me/theorems/cc51d859-a185-485f-a9f4-7bb5192ccac9
-- title:
--   Pullback Sections: fr Map bc Pt R
-- statement:
--   The Pullback Sections construction uses the fr Map bc Pt R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L151-L154

import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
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
variable (Xo c)
variable {Xo c}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_bcPtR (hG : BcGenRSt Xo c) (hL : BcLieRSt Xo c) (p : TRing c.F) {T : Type} [CommRing T]
    [Algebra c.F T] (ψ : p.R →ₐ[c.F] T) (y : FrPt Xo c p.R) : FrMap ψ y (bcPtR hG hL p ψ y) := by sorry
