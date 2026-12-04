-- Prove2me | Theorems.hex_d2.hex_c9.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_normalsLemmaG3_holds
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.normalsLemmaG3_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:34:41.606562+00:00
-- url     : https://prove2.me/theorems/d2c9a926-353a-5762-bb84-6ce59ece6b40
-- title:
--   Normal Vector Pairings: normals Lemma G3 holds
-- statement:
--   The Normal Vector Pairings construction uses the normals Lemma G3 holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LemmaG3OfCoefficients.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LemmaG3OfCoefficients.lean#L102-L111

import Mathlib
import Definitions.hex_0b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfInputs
import Definitions.hex_cd.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfCoefficients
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
open Module Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
set_option maxHeartbeats 1600000
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.normalsLemmaG3_holds : UnitaryNormalVectorCount := by sorry
