-- Prove2me | Theorems.hex_bb.hex_d5.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_diag
-- name    : GlobalTheory.AlgWtF.DDHw.sqAct_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:37.540505+00:00
-- url     : https://prove2.me/theorems/bbd5dce0-4415-519b-b18d-2df76414314e
-- title:
--   DDHw: sq Act diag
-- statement:
--   The DDHw construction uses the sq Act diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L81-L102

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable (K : Type) [Field K]

theorem GlobalTheory.AlgWtF.DDHw.sqAct_diag (n : ℕ) (mu : DomWeight n) (t : Fin n → Kˣ) :
    sqAct K n mu (diagGL K n t) (extremal K n mu) = ((∏ j, t j ^ mu.w j : Kˣ) : K) • extremal K n mu := by sorry
