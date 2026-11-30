-- Prove2me | Theorems.hex_c0.hex_3d.Thm_Formalism_MainNotions_BridgeLemma_family_exponent_of_formal_degree
-- name    : Formalism.MainNotions.BridgeLemma.family_exponent_of_formal_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:45.75638+00:00
-- url     : https://prove2.me/theorems/c03d19a1-d148-5f53-b4b4-a7f4049fe82e
-- title:
--   Bridge Lemma: family exponent of formal degree
-- statement:
--   The Bridge Lemma construction uses the family exponent of formal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L456-L459

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
variable {eps : ℝ} {Fm : FamP eps}

theorem Formalism.MainNotions.BridgeLemma.family_exponent_of_formal_degree {C0 Cg cb Cu cT CT ep0 CV C4 : ℝ} (h40 : 40 ≤ sCl Fm) (hep : ep0 ≤ 1 / 2) (hC : 4 ≤ C4)
    (h : LocalBesselAndTopKernel.FamilyTopBound Fm C0 Cg cb Cu cT CT ep0 CV) : LocalBesselAndTopKernel.SchurOrthogonalityRealPlace Fm C0 Cg cb Cu cT CT C4 := by sorry
