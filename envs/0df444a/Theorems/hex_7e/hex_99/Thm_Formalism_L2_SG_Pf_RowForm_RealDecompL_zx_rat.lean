-- Prove2me | Theorems.hex_7e.hex_99.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_zx_rat
-- name    : Formalism.L2.SG.Pf.RowForm.RealDecompL.zx_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:06:15.016897+00:00
-- url     : https://prove2.me/theorems/7e99fde4-c46c-56b8-bd88-2f701716c8a3
-- title:
--   Real Decomp L: zx rat
-- statement:
--   The Real Decomp L construction uses the zx rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L220-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L220-L238

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Pf.RowForm.RealDecompL.zx_rat (t : TermOp.GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') (v : InfinitePlace X.B.I.F) :
    RealObj.ZX X u u' 1 t.pt.1 v = (ZhatL (lf D (X.Fu u)) t.frame).map (embS D (X.pl v)) := by sorry
