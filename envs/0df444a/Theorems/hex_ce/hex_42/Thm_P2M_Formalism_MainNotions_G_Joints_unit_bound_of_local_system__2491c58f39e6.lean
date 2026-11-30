-- Prove2me | Theorems.hex_ce.hex_42.Thm_P2M_Formalism_MainNotions_G_Joints_unit_bound_of_local_system__2491c58f39e6
-- name    : P2M_Formalism_MainNotions_G_Joints_unit_bound_of_local_system__2491c58f39e6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:45.381533+00:00
-- url     : https://prove2.me/theorems/ce42fbab-cab6-5c5f-b99b-dcca51513a11
-- title:
--   P2 M Formalism Main Notions G Joints unit bound of local system  2491c58f39e6: P2 M Formalism Main Notions G Joints unit bound of local system  2491c58f39e6
-- statement:
--   The P2 M Formalism Main Notions G Joints unit bound of local system  2491c58f39e6 construction uses the P2 M Formalism Main Notions G Joints unit bound of local system  2491c58f39e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean#L231-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsTw.lean#L231-L239

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_56.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_JointsTw
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem P2M_Formalism_MainNotions_G_Joints_unit_bound_of_local_system__2491c58f39e6 (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (Dx : DivX D)
    (W : Formalism.MainNotions.WeilJacquetShalikaLaw.TwLoc D Y) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ)
    (hP : Formalism.BasicNotions.ErrDefs D L Xe lev K ce → ∀ μ, Formalism.BasicNotions.DV.Used D μ → ∀ (hT : GatTies D), LatTied hT X (W.Yt μ) →
      ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      D.what₂.places.resChar w ∉ Dx.Qp μ →
      SysUAt D L X (W.Yt μ) u w hg (Formalism.MainNotions.WeilJacquetShalikaLaw.lowS L Xe K ce sp u w))
    (hNum : Formalism.MainNotions.FormalGroupSystem.SmallResidueCharComparison D L X Y K) (hK : K.Nonneg) (hPr1 : 1 ≤ K.Pr1) (P : ParameterChoice' D L) :
    Formalism.MainNotions.WeilJacquetShalikaLaw.unitBoundAtTwistedPlaces D L X Y K Dx W lev Xe ce sp := by sorry

alias «Formalism».«MainNotions».«G».«Joints».«unit_bound_of_local_system'» := P2M_Formalism_MainNotions_G_Joints_unit_bound_of_local_system__2491c58f39e6
