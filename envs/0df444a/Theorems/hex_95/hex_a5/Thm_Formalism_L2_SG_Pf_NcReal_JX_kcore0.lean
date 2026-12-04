-- Prove2me | Theorems.hex_95.hex_a5.Thm_Formalism_L2_SG_Pf_NcReal_JX_kcore0
-- name    : Formalism.L2.SG.Pf.NcReal.JX.kcore0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:38:03.571156+00:00
-- url     : https://prove2.me/theorems/95a50e3d-00c4-5c9e-8ed9-d9b8a92740cb
-- title:
--   JX: kcore0
-- statement:
--   The JX construction uses the kcore0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L273-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L273-L301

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

theorem Formalism.L2.SG.Pf.NcReal.JX.kcore0 (cx cx' cy cy' : WlocSk.NB.CI k r → ℂ) (sx sx' : Fin r → ℝ) (b a : Fin r)
    (hAx : WlocSk.NB.cA cx = WlocSk.NB.cA cx') (hBx : WlocSk.NB.cB cx = WlocSk.NB.cB cx')
    (hAy : WlocSk.NB.cA cy = WlocSk.NB.cA cy') (hBy : WlocSk.NB.cB cy = WlocSk.NB.cB cy')
    (hΔ : ∀ c d : Fin r, b ≤ c → a ≤ d → (c, d) ≠ (b, a) → WlocSk.NB.cK cx sx c d = WlocSk.NB.cK cx' sx' c d) :
    WlocSk.NB.dlt (WlocSk.NB.phi0 cx sx) cy = WlocSk.NB.dlt (WlocSk.NB.phi0 cx' sx') cy' +
        (WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy ∧
      ((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) b a =
        WlocSk.NB.cK cx sx b a - WlocSk.NB.cK cx' sx' b a ∧
      ∀ i j, star (((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) j i) =
        -((WlocSk.NB.cF cy)ᴴ * (WlocSk.NB.cK cx sx - WlocSk.NB.cK cx' sx') * WlocSk.NB.cF cy) i j := by sorry
