-- Prove2me | Theorems.hex_bb.hex_53.Thm_GlobalTheory_TwistDual_hT_coord
-- name    : GlobalTheory.TwistDual.hT_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:44:21.215882+00:00
-- url     : https://prove2.me/theorems/bb53d856-ae89-5c43-8492-609094a7d1fb
-- title:
--   Twist Dual: h T coord
-- statement:
--   The Twist Dual construction uses the h T coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsotropicDualFrameOfSplitEmbedding.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsotropicDualFrameOfSplitEmbedding.lean#L15-L23

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ed.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FromColsMulVecEqZero
import Definitions.hex_43.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbedding
import Theorems.hex_3b.hex_19.Thm_GlobalTheory_AutFunCounterexample_hT_coord
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_WeilUnramifiedCompare_hT_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistDual
variable {D : D7}

theorem GlobalTheory.TwistDual.hT_coord (V : HSp D) (x y : V.V) :
    V.hT x y = ∑ i, ∑ j, star (V.frame.repr x i) * V.gram i j * V.frame.repr y j := by sorry
