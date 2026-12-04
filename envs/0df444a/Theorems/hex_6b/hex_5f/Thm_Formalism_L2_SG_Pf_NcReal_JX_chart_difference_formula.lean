-- Prove2me | Theorems.hex_6b.hex_5f.Thm_Formalism_L2_SG_Pf_NcReal_JX_chart_difference_formula
-- name    : Formalism.L2.SG.Pf.NcReal.JX.chart_difference_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:33:33.703438+00:00
-- url     : https://prove2.me/theorems/6b5f39c4-8219-51d7-939b-3dd85f11f680
-- title:
--   JX: chart difference formula
-- statement:
--   The JX construction uses the chart difference formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L262-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L262-L271

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.chart_difference_formula (cx cy : WlocSk.NB.CI k r → ℂ) (sx : Fin r → ℝ) :
    WlocSk.NB.dlt (WlocSk.NB.phi0 cx sx) cy =
      (WlocSk.NB.cF cy)ᴴ * ((WlocSk.NB.cF cx)ᴴ * (WlocSk.NB.cB cx * WlocSk.NB.cE cy)) +
        (WlocSk.NB.cF cy)ᴴ * WlocSk.NB.cM cx sx * WlocSk.NB.cF cy := by sorry
