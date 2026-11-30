-- Prove2me | Theorems.hex_a8.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:52:58.798804+00:00
-- url     : https://prove2.me/theorems/a8055b75-5ebf-55b8-a068-b4b6f740b234
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg pivot Minor top Left 741c6e10133a: P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg pivot Minor t
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg pivot Minor top Left 741c6e10133a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Minor Trdeg pivot Minor top Left 741c6e10133a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean#L24-L35

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a {n j : ℕ} (h : j ≤ n) (M : Matrix (Fin n) (Fin n) R) (a : Fin (j - 1)) (b : Fin j)
    (A : Fin (n - 1)) (B : Fin n) (hA : (A : ℕ) = a) (hB : (B : ℕ) = b) :
    pivotMinor M A B = pivotMinor (topLeft h M) a b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HodgeFlagMinorTrdeg».«pivotMinor_topLeft» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a
