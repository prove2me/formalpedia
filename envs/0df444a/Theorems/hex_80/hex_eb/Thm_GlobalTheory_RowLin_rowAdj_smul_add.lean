-- Prove2me | Theorems.hex_80.hex_eb.Thm_GlobalTheory_RowLin_rowAdj_smul_add
-- name    : GlobalTheory.RowLin.rowAdj_smul_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:44:48.491407+00:00
-- url     : https://prove2.me/theorems/80eb4373-4f03-597b-bdcd-9afca9cf4bac
-- title:
--   Row Lin: row Adj smul add
-- statement:
--   The Row Lin construction uses the row Adj smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointFrameRowReductionConjLinearIntegers.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointFrameRowReductionConjLinearIntegers.lean#L38-L59

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionConjLinearIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLin
variable {D : D7}

theorem GlobalTheory.RowLin.rowAdj_smul_add (T : HSp D) (βT : GL (Fin T.rank) (EAf D)) (a e : AE D)
    (u v : Fin T.rank → D.host.E) (c : D.host.E) :
    GlobalTheory.LiftDat.rowAdj T βT a e (c • u + v) =
      toEAf D (incA D (starRingEnd D.host.E c)) • GlobalTheory.LiftDat.rowAdj T βT a e u + GlobalTheory.LiftDat.rowAdj T βT a e v := by sorry
