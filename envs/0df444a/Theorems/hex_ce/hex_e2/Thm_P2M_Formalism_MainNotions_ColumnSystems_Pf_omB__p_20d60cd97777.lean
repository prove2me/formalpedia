-- Prove2me | Theorems.hex_ce.hex_e2.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__p_20d60cd97777
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__p_20d60cd97777
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:17.674643+00:00
-- url     : https://prove2.me/theorems/cee21857-401e-5b90-bb29-40ce4ef47882
-- title:
--   P2 M Formalism Main Notions Column Systems Pf om B  p 20d60cd97777: P2 M Formalism Main Notions Column Systems Pf om B  p 20d60cd97777
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf om B  p 20d60cd97777 construction uses the P2 M Formalism Main Notions Column Systems Pf om B  p 20d60cd97777 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L82-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L82-L103

import Definitions.hex_d4.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LevOfSymVar
import Definitions.hex_8d.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__p_20d60cd97777 (b : SegBlock (segS X.TT j) X.m) :
    OmB X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) b (ωp C0 CE1 CE2 X j) (ωpL X j) = b.oPlus := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«omB_ωp» := P2M_Formalism_MainNotions_ColumnSystems_Pf_omB__p_20d60cd97777
