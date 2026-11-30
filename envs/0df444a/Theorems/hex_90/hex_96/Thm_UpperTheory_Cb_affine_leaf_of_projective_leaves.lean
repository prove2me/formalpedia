-- Prove2me | Theorems.hex_90.hex_96.Thm_UpperTheory_Cb_affine_leaf_of_projective_leaves
-- name    : UpperTheory.Cb.affine_leaf_of_projective_leaves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T00:15:11.223145+00:00
-- url     : https://prove2.me/theorems/9096d69f-f08c-4622-bc6c-aae497ec0050
-- title:
--   Cb: affine leaf of projective leaves
-- statement:
--   The Cb construction uses the affine leaf of projective leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/AffineLeafOfProjectiveLeaves.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/AffineLeafOfProjectiveLeaves.lean#L119-L127

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfAffineBijective
import Definitions.hex_f3.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfConstantSection
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedAffineBijective
import Definitions.hex_a4.hex_d2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InclusionConnectedTwist
import Definitions.hex_3c.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedOfUnimodularSub
import Definitions.hex_ab.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveFirstProjection
import Definitions.hex_9c.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_VectorBundleAffineRep
import Definitions.hex_01.hex_2e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveAffineRepresentable
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentableOfAffine
import Definitions.hex_73.hex_df.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AffineLeafOfProjectiveLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff

theorem UpperTheory.Cb.affine_leaf_of_projective_leaves :
    LateralTheory.E.t_E6Cut.LeafProj → LateralTheory.E.t_E6Cut.LeafExc → LateralTheory.E.t_E6Cut.LeafHI → LateralTheory.E.t_E6Cut.LeafAff := by sorry
