-- Prove2me | Theorems.hex_b1.hex_fa.Thm_PositivityTheory_RgUd_expBound
-- name    : PositivityTheory.RgUd.expBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T08:33:44.586729+00:00
-- url     : https://prove2.me/theorems/b1fabadd-eb67-5189-9981-d4ba204d280a
-- title:
--   Rg Ud: exp Bound
-- statement:
--   The Rg Ud construction uses the exp Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/BernsteinExponentBounds/ExpBound.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/BernsteinExponentBounds/ExpBound.lean#L7-L8

import Definitions.hex_15.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_BesselSum
import Definitions.hex_df.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCell
import Definitions.hex_56.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ExpBoundOf
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Theorems.hex_5c.hex_32.Thm_PositivityTheory_RgUd_Exp_Final_expBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd

theorem PositivityTheory.RgUd.expBound (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : ExpBound k := by sorry
