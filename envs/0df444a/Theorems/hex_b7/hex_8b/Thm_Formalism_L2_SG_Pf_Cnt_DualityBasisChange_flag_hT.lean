-- Prove2me | Theorems.hex_b7.hex_8b.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_flag_hT
-- name    : Formalism.L2.SG.Pf.Cnt.DualityBasisChange.flag_hT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:04.701723+00:00
-- url     : https://prove2.me/theorems/b78b58da-b789-59e8-b8de-0b1f5426e771
-- title:
--   Duality Basis Change: flag h T
-- statement:
--   The Duality Basis Change construction uses the flag h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L66-L81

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
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.Cnt.DualityBasisChange.flag_hT {T : D.host.E} (F : FlagG (VS D) D.R.rS T) (a b : Fin (D.R.rS + 1)) :
    (VS D).hT (F.fvec a) (F.fvec b) = if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then -T else 0 := by sorry
