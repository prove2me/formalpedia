-- Prove2me | Theorems.hex_b9.hex_2e.Thm_GlobalTheory_UTraitExt_uTraitExtSt
-- name    : GlobalTheory.UTraitExt.uTraitExtSt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:25:55.505706+00:00
-- url     : https://prove2.me/theorems/b92e9917-84e8-51dd-a549-a8d685edf806
-- title:
--   UTrait Ext: u Trait Ext St
-- statement:
--   The UTrait Ext construction uses the u Trait Ext St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitThroughModuliGenericPoint.lean#L54-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitThroughModuliGenericPoint.lean#L54-L81

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_15.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtPelUnif
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_7b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUnitaryPointGenericFibreStatement
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UTraitExt

theorem GlobalTheory.UTraitExt.uTraitExtSt : UTraitExtSt := by sorry
