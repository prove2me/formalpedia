-- Prove2me | Theorems.hex_78.hex_0d.Thm_Formalism_L2_SG_Pf_rowForm_alg
-- name    : Formalism.L2.SG.Pf.rowForm_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:06:00.248906+00:00
-- url     : https://prove2.me/theorems/780d9701-a7d0-5200-9696-80f633ea8c29
-- title:
--   Pf: row Form alg
-- statement:
--   The Pf construction uses the row Form alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence.lean#L123-L131

import Mathlib
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.rowForm_alg (c S n0c g κ nc α mR : ℝ) (hN : nc = n0c * g / (α * κ)) (hnc : 0 < nc) (hα : 0 < α) (hκ : 0 < κ)
    (hm : 0 < mR) (hg : 0 < g) : c * (S / mR) = n0c * (g / (κ * (nc * α) * mR) * (c * S)) := by sorry
