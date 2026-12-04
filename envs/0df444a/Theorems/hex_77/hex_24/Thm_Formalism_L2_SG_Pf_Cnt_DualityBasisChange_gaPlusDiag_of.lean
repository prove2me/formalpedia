-- Prove2me | Theorems.hex_77.hex_24.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaPlusDiag_of
-- name    : Formalism.L2.SG.Pf.Cnt.DualityBasisChange.gaPlusDiag_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:00:10.090546+00:00
-- url     : https://prove2.me/theorems/7724332d-42b7-53c2-858b-2fb2c6a7ab30
-- title:
--   Duality Basis Change: ga Plus Diag of
-- statement:
--   The Duality Basis Change construction uses the ga Plus Diag of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L171-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L171-L195

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.Cnt.DualityBasisChange.gaPlusDiag_of (hF : FrameBasisL) (hJ : JordanL) : GaPlusDiag := by sorry
