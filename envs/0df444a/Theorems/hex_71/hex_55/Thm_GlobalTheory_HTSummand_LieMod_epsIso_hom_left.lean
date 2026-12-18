-- Prove2me | Theorems.hex_71.hex_55.Thm_GlobalTheory_HTSummand_LieMod_epsIso_hom_left
-- name    : GlobalTheory.HTSummand.LieMod.epsIso_hom_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:34:06.394525+00:00
-- url     : https://prove2.me/theorems/7155a4e3-746d-5765-a908-f52ccfd1797e
-- title:
--   Lie Mod: eps Iso hom left
-- statement:
--   The Lie Mod construction uses the eps Iso hom left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionModHodgeFiltration.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionModHodgeFiltration.lean#L22-L22

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTSummand GlobalTheory.HTSummand.LieMod
variable {R : Type} [CommRing R]

theorem GlobalTheory.HTSummand.LieMod.epsIso_hom_left : (epsIso (R := R)).hom.left = 𝟙 _ := by sorry

attribute [defeq] GlobalTheory.HTSummand.LieMod.epsIso_hom_left
