-- Prove2me | Theorems.hex_aa.hex_f9.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_cLoc_eq
-- name    : PositivityTheory.jumpWindows.CornerGLContinuity.cLoc_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:22:02.163315+00:00
-- url     : https://prove2.me/theorems/aaf988f4-fb0c-57dd-a4e5-f490c3b80c4b
-- title:
--   Corner GLContinuity: c Loc eq
-- statement:
--   The Corner GLContinuity construction uses the c Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L29-L31

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_87.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerGLContinuity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CornerGLContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem PositivityTheory.jumpWindows.CornerGLContinuity.cLoc_eq (w : Pl E) (x : GA E a) :
    cLoc w x = GeneralLinearGroup.map (pLoc E w) (GeneralLinearGroup.map (pFin E) x) := by sorry
