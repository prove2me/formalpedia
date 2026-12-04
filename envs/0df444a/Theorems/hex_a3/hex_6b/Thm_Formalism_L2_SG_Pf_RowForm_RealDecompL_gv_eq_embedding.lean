-- Prove2me | Theorems.hex_a3.hex_6b.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_gv_eq_embedding
-- name    : Formalism.L2.SG.Pf.RowForm.RealDecompL.gv_eq_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:05:34.447062+00:00
-- url     : https://prove2.me/theorems/a36bab4e-edbf-5294-82af-980e3f0f64d7
-- title:
--   Real Decomp L: gv eq embedding
-- statement:
--   The Real Decomp L construction uses the gv eq embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L345-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompL.lean#L345-L368

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.RowForm.RealDecompL.gv_eq_embedding (w : Point D.host.E (D.R.rS + 1)) (γ : X.B.I.Ginf) (hγ : RealObj.IsPtRep X u u' w γ)
    (v : InfinitePlace X.B.I.F) :
    ((RealObj.Gv (RealObj.Tw u) (RealObj.Tw u') (RealObj.ZX X u u' 1 γ v) : ℝ) : ℂ) =
      embS D (X.pl v) (LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T w) := by sorry
