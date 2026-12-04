-- Prove2me | Theorems.hex_53.hex_28.Thm_GlobalTheory_DefLift_ColComb_rename_rowLie
-- name    : GlobalTheory.DefLift.ColComb.rename_rowLie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:33:59.993044+00:00
-- url     : https://prove2.me/theorems/5328f461-e751-56fc-b83d-28b7f7263d7a
-- title:
--   Col Comb: rename row Lie
-- statement:
--   The Col Comb construction uses the rename row Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegree.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColLieOperatorEqSumColUnitaryActionBddDegree.lean#L53-L58

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ColComb
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.ColComb.rename_rowLie (τ : ι) (k l : Fin n) (Q : Pol ι n m) :
    MvPolynomial.rename (sw ι n m) (rowLie m τ k l Q) = colLie m τ k l (MvPolynomial.rename (sw ι n m) Q) := by sorry
