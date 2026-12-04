-- Prove2me | Theorems.hex_7d.hex_9f.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_sumZ
-- name    : Formalism.L2.SG.Pf.NcVal.VolOrdW.sumZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:17.424973+00:00
-- url     : https://prove2.me/theorems/7d9fc203-d847-5c76-a085-b37f335a4fa8
-- title:
--   Vol Ord W: sum Z
-- statement:
--   The Vol Ord W construction uses the sum Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdA.lean#L179-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdA.lean#L179-L193

import Mathlib
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_6b.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolOrdW

theorem Formalism.L2.SG.Pf.NcVal.VolOrdW.sumZ (r : ℕ) :
    ∑ p : Fin (r + 1) × Fin (r + 1),
        (1 - 2 * (-((r : ℝ) - ((p.1 : ℕ) : ℝ)) + -((r : ℝ) - ((p.2 : ℕ) : ℝ)))) =
      ((r : ℝ) + 1) ^ 2 * (2 * r + 1) := by sorry
