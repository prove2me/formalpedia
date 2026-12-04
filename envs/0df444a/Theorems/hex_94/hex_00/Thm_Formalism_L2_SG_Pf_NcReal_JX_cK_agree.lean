-- Prove2me | Theorems.hex_94.hex_00.Thm_Formalism_L2_SG_Pf_NcReal_JX_cK_agree
-- name    : Formalism.L2.SG.Pf.NcReal.JX.cK_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:34:09.886916+00:00
-- url     : https://prove2.me/theorems/94000906-a4af-5bf9-b3f0-821c7d7bddde
-- title:
--   JX: c K agree
-- statement:
--   The JX construction uses the c K agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L303-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L303-L324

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

theorem Formalism.L2.SG.Pf.NcReal.JX.cK_agree (T : ℝ) (x x' : ∀ q : CBlk r, CSpc ι k q) (v : ι) (b a : Fin r)
    (hK : ∀ q : LsNc5.LtPair r, b.val + a.val < q.1.1.val + q.1.2.val → x (Sum.inr (Sum.inl q)) = x' (Sum.inr (Sum.inl q)))
    (hD : ∀ c : Fin r, b.val + a.val < 2 * c.val → x (Sum.inr (Sum.inr c)) = x' (Sum.inr (Sum.inr c)))
    (c d : Fin r) (hbc : b ≤ c) (had : a ≤ d) (hne : (c, d) ≠ (b, a)) :
    WlocSk.NB.cK (chAt T x v).1 (chAt T x v).2 c d = WlocSk.NB.cK (chAt T x' v).1 (chAt T x' v).2 c d := by sorry
