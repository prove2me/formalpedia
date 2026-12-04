-- Prove2me | Theorems.hex_94.hex_02.Thm_P2M_Formalism_L2_SG_Pf_MainEqClass_lam__eq_fc13a35669da
-- name    : P2M_Formalism_L2_SG_Pf_MainEqClass_lam__eq_fc13a35669da
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:26.206363+00:00
-- url     : https://prove2.me/theorems/9402b320-1430-5848-a837-eb1c40f8521d
-- title:
--   P2 M Formalism L2 SG Pf Main Eq Class lam  eq fc13a35669da: P2 M Formalism L2 SG Pf Main Eq Class lam  eq fc13a35669da
-- statement:
--   The P2 M Formalism L2 SG Pf Main Eq Class lam  eq fc13a35669da construction uses the P2 M Formalism L2 SG Pf Main Eq Class lam  eq fc13a35669da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L110-L112

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqClass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_MainEqClass_lam__eq_fc13a35669da {t t' : TauC Y u u} (h : (Y.tO u u).rowOf t = (Y.tO u u).rowOf t') : t.lam' = t'.lam' := by sorry

alias «Formalism».«L2».«SG».«Pf».«MainEqClass».«lam'_eq» := P2M_Formalism_L2_SG_Pf_MainEqClass_lam__eq_fc13a35669da
