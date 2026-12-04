-- Prove2me | Theorems.hex_5d.hex_04.Thm_GlobalTheory_AlgWtF_DDHw_rowAct_hw
-- name    : GlobalTheory.AlgWtF.DDHw.rowAct_hw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:01:35.242677+00:00
-- url     : https://prove2.me/theorems/5d0454da-6201-583b-8efc-6ae75f1bc4f5
-- title:
--   DDHw: row Act hw
-- statement:
--   The DDHw construction uses the row Act hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L53-L59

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

theorem GlobalTheory.AlgWtF.DDHw.rowAct_hw (n : ℕ) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i = 1) (ν : Fin n → ℕ) :
    Formalism.GradedWeylDivisibility.rowAct K (n := n) M (Formalism.GradedWeylDivisibility.hw K le_rfl ν) = Formalism.GradedWeylDivisibility.hw K le_rfl ν := by sorry
