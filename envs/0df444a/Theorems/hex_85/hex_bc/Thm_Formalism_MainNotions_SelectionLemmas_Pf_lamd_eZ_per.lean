-- Prove2me | Theorems.hex_85.hex_bc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lamd_eZ_per
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lamd_eZ_per
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:06:21.646201+00:00
-- url     : https://prove2.me/theorems/85bc62d7-a1b2-431d-86b2-2aaf331f4d3d
-- title:
--   Pf: lamd e Z per
-- statement:
--   The Pf construction uses the lamd e Z per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/BfamAtWLetterEq.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/BfamAtWLetterEq.lean#L19-L25

import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_9f.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)
omit [NeZero n'] [NeZero r]

theorem Formalism.MainNotions.SelectionLemmas.Pf.lamd_eZ_per (e : Fin X.F.J → Fin r → ℕ) (j m : ℤ) : X.eZ e (j + m * X.F.J) = X.eZ e j := by sorry
