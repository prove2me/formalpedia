-- Prove2me | Theorems.hex_85.hex_38.Thm_GlobalTheory_RowDivMem_weight_wZ
-- name    : GlobalTheory.RowDivMem.weight_wZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:38:01.824833+00:00
-- url     : https://prove2.me/theorems/85388be7-f36a-5eb7-823a-0a94d63f51ed
-- title:
--   Row Div Mem: weight w Z
-- statement:
--   The Row Div Mem construction uses the weight w Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean#L103-L107

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowDivMem
variable {O : Type} [CommRing O] {N : ℕ}

theorem GlobalTheory.RowDivMem.weight_wZ (d : Fin N × Fin N →₀ ℕ) (c : Fin N) :
    Finsupp.weight (wZ N) d c = (Finsupp.weight (rowW N N) d c : ℤ) := by sorry
