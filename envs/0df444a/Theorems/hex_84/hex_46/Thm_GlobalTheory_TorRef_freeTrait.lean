-- Prove2me | Theorems.hex_84.hex_46.Thm_GlobalTheory_TorRef_freeTrait
-- name    : GlobalTheory.TorRef.freeTrait
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:37:33.883305+00:00
-- url     : https://prove2.me/theorems/8446620a-1f26-51ee-841f-a01cfada7389
-- title:
--   Tor Ref: free Trait
-- statement:
--   The Tor Ref construction uses the free Trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeTraitHolds.lean#L59-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FreeTraitHolds.lean#L59-L101

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSectionsStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLevelZeroSectionsStatement
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelationStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
import Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.freeTrait : FreeTraitSt := by sorry
