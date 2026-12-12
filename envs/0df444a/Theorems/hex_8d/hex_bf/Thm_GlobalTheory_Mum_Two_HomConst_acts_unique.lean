-- Prove2me | Theorems.hex_8d.hex_bf.Thm_GlobalTheory_Mum_Two_HomConst_acts_unique
-- name    : GlobalTheory.Mum.Two.HomConst.acts_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:36:28.835262+00:00
-- url     : https://prove2.me/theorems/8dbf56b4-c0c7-5b2e-aed7-8f2c215631e4
-- title:
--   Hom Const: acts unique
-- statement:
--   The Hom Const construction uses the acts unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupHomCharacterMapConstant.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupHomCharacterMapConstant.lean#L56-L69

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismCharacterMapConstant
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstant
import Theorems.hex_e8.hex_cf.Thm_GlobalTheory_EndConst_acts_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.HomConst
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ : DegPre R} {e : ℕ}
  {G₁ G₂ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]

theorem GlobalTheory.Mum.Two.HomConst.acts_unique [IsAdicComplete I R] (g₁ : GtCoord I D₁ e G₁) (g₂ : GtCoord I D₂ e G₂)
    {a : (thickObj R I e G₁).left ⟶ (thickObj R I e G₂).left} {f f' : D₂.X → D₁.X}
    (h : Acts g₁ g₂ a f) (h' : Acts g₁ g₂ a f') : f = f' := by sorry
