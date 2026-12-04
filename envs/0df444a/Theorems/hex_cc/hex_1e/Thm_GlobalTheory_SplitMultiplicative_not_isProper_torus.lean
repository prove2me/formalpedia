-- Prove2me | Theorems.hex_cc.hex_1e.Thm_GlobalTheory_SplitMultiplicative_not_isProper_torus
-- name    : GlobalTheory.SplitMultiplicative.not_isProper_torus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:06:17.839905+00:00
-- url     : https://prove2.me/theorems/cc1e404d-30ef-537f-bee8-a4dccfb1a33d
-- title:
--   Split Multiplicative: not is Proper torus
-- statement:
--   The Split Multiplicative construction uses the not is Proper torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSemiAbelianAndSpecialFibre.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSemiAbelianAndSpecialFibre.lean#L188-L191

import Mathlib
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationUnconditiona
import Definitions.hex_1f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianAndSpecialFibre
import Theorems.hex_f9.hex_3a.Thm_GlobalTheory_MultiplicativeTorusSetting_not_isProper_torus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SplitMultiplicative
open IsLocalRing
open GlobalTheory.UU GlobalTheory.MultiplicativeTorusSetting GlobalTheory.TateUnif

theorem GlobalTheory.SplitMultiplicative.not_isProper_torus (k : Type) [Field k] :
    ¬ IsProper (splitTorus (Spec (CommRingCat.of k)) ℤ).hom := by sorry
