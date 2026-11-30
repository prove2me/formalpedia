-- Prove2me | Theorems.hex_66.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcEx_of
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.bcEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:18.470602+00:00
-- url     : https://prove2.me/theorems/66b74a70-2ebc-5702-ac2a-59a66ea6d4a1
-- title:
--   Pullback Sections: bc Ex of
-- statement:
--   The Pullback Sections construction uses the bc Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/BcField.lean#L109-L112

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.bcEx_of (hG : BcGenSt Xo c) (hL : BcLieSt Xo c) (σ : c.F →+* ℂ) : BCEx Xo c σ := by sorry
