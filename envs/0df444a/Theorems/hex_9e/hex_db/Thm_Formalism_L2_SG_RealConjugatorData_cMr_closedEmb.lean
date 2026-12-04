-- Prove2me | Theorems.hex_9e.hex_db.Thm_Formalism_L2_SG_RealConjugatorData_cMr_closedEmb
-- name    : Formalism.L2.SG.RealConjugatorData.cMr_closedEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:50.800035+00:00
-- url     : https://prove2.me/theorems/9edbda04-8c2a-51a8-bab2-fbeedea4f371
-- title:
--   Real Conjugator Data: c Mr closed Emb
-- statement:
--   The Real Conjugator Data construction uses the c Mr closed Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L53-L73

import Definitions.hex_7e.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootCoordinatesIndex
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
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
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealConjugatorData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (γ : X.B.I.Ginf) (τ : D.what₂.Tau)
local notation "NN" => 2 * D.R.rS + D.R.k + 1

theorem Formalism.L2.SG.RealConjugatorData.cMr_closedEmb : Topology.IsClosedEmbedding (cMr C γ τ) := by sorry
