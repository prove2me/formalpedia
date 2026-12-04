-- Prove2me | Theorems.hex_9e.hex_a8.Thm_GlobalTheory_TwistDual_adj_eq
-- name    : GlobalTheory.TwistDual.adj_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:25:07.648607+00:00
-- url     : https://prove2.me/theorems/9ea8399a-390a-5dd5-b175-f7bf2d9c3202
-- title:
--   Twist Dual: adj eq
-- statement:
--   The Twist Dual construction uses the adj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsotropicDualFrameOfSplitEmbedding.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsotropicDualFrameOfSplitEmbedding.lean#L11-L13

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ed.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FromColsMulVecEqZero
import Definitions.hex_43.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbedding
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

theorem GlobalTheory.TwistDual.adj_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) D.host.E) : adj D A = Aᴴ := by sorry
