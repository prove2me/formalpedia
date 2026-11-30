-- Prove2me | Theorems.hex_96.hex_95.Thm_GlobalTheory_SlopeCompare_multinomial_permExp
-- name    : GlobalTheory.SlopeCompare.multinomial_permExp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:11:21.793136+00:00
-- url     : https://prove2.me/theorems/9695fb39-07f4-410c-83c6-a570e8bc935c
-- title:
--   Slope Compare: multinomial perm Exp
-- statement:
--   The Slope Compare construction uses the multinomial perm Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMeanOfSlopesMean.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMeanOfSlopesMean.lean#L26-L34

import Mathlib
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_23.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EqualVolumeMeanCorrection
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfSlopesMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Formalism.MainNotions.DIV.Align Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.SlopeCompare
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.SlopeCompare.multinomial_permExp (σ : ι → Equiv.Perm (Fin N)) :
    (permExp σ).multinomial = (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial := by sorry
