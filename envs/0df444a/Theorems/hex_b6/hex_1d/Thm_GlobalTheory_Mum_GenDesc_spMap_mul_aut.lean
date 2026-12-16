-- Prove2me | Theorems.hex_b6.hex_1d.Thm_GlobalTheory_Mum_GenDesc_spMap_mul_aut
-- name    : GlobalTheory.Mum.GenDesc.spMap_mul_aut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:59:39.17785+00:00
-- url     : https://prove2.me/theorems/b61da3a4-7ccc-5891-b1d0-05c0d2214483
-- title:
--   Gen Desc: sp Map mul aut
-- statement:
--   The Gen Desc construction uses the sp Map mul aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleGaloisDescentAbelianVarietyFinit.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleGaloisDescentAbelianVarietyFinit.lean#L19-L22

import Mathlib
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotIsGaloisCoverTrivial
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_cc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCover
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_38.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfFiniteGeneratingAutomorphismsStatement
import Definitions.hex_17.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearisationInvariantRigidifiedBundleStatement
import Definitions.hex_e6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleGaloisDescentAbelianVarietyFinit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.GenDesc

theorem GlobalTheory.Mum.GenDesc.spMap_mul_aut {K' : Type} [Field K'] (a b : K' ≃+* K') :
    spMap ((a * b : K' ≃+* K') : K' →+* K') = spMap (a : K' →+* K') ≫ spMap (b : K' →+* K') := by sorry
