-- Prove2me | Theorems.hex_74.hex_65.Thm_P2M_GlobalTheory_HomFixUniv_snd___e36a78edc18c
-- name    : P2M_GlobalTheory_HomFixUniv_snd___e36a78edc18c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:35.859581+00:00
-- url     : https://prove2.me/theorems/74652334-8b97-5a5d-9a0b-d0b872c32e01
-- title:
--   P2 M Global Theory Hom Fix Univ snd   e36a78edc18c: P2 M Global Theory Hom Fix Univ snd   e36a78edc18c
-- statement:
--   The P2 M Global Theory Hom Fix Univ snd   e36a78edc18c construction uses the P2 M Global Theory Hom Fix Univ snd   e36a78edc18c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpHomOfProportionalGeneratingCombinations.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpHomOfProportionalGeneratingCombinations.lean#L73-L85

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackSectionsProportionalToCombinationsStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEmbedOfBaseChangeStableBasisStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpHomOfProportionalGeneratingCombinations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv

theorem P2M_GlobalTheory_HomFixUniv_snd___e36a78edc18c {Rg : Type} [CommRing Rg] (B : Over (Sp Rg)) : (snd (topS Rg) B).left ≫ θ B = 𝟙 _ := by sorry

alias «GlobalTheory».«HomFixUniv».«snd_θ» := P2M_GlobalTheory_HomFixUniv_snd___e36a78edc18c
