-- Prove2me | Theorems.hex_81.hex_2e.Thm_Formalism_L2_Pj_toE_ord_eq
-- name    : Formalism.L2.Pj.toE_ord_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:55.831251+00:00
-- url     : https://prove2.me/theorems/812e17ee-bd67-54ed-b7ed-3f37621e1945
-- title:
--   Pj: to E ord eq
-- statement:
--   The Pj construction uses the to E ord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L212-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L212-L217

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism Formalism.L2 Formalism.L2.Pj
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}
variable (ζ : Pts O A) [IsDVRAt ζ]
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (F : Type) [Field F] [Algebra V F]
  [IsFractionRing V F] (ι : Loc ζ →+* V)
variable {ζ ι}
variable (ζ ι)
variable {ζ ι}

theorem Formalism.L2.Pj.toE_ord_eq (h : IsUnif A ϖ) (hι : AddValPres ζ ι) (x : A) :
    toE (ord ϖ ζ x) = nval V 1 (phiAt ζ F ι h hι x) := by sorry
