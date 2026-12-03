-- Prove2me | Theorems.hex_a4.hex_9a.Thm_GlobalTheory_EndConst_acts_down
-- name    : GlobalTheory.EndConst.acts_down
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:59:56.615209+00:00
-- url     : https://prove2.me/theorems/a49ad0d0-71f6-5283-9069-1c9370ee0032
-- title:
--   End Const: acts down
-- statement:
--   The End Const construction uses the acts down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEndomorphismCharacterMapConstant.lean#L66-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEndomorphismCharacterMapConstant.lean#L66-L84

import Mathlib
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismCharacterMapConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory
open GlobalTheory.EndConst
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.EndConst.acts_down {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    (U : UnifPre I D A G) (aG : G ⟶ G) {f : D.toPre.X → D.toPre.X}
    (h : Acts (U.gt (e + 1)) ((Over.pullback (thick R I (e + 1))).map aG).left f) :
    Acts (U.gt e) ((Over.pullback (thick R I e)).map aG).left f := by sorry
