-- Prove2me | Theorems.hex_79.hex_4f.Thm_P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9
-- name    : P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:29:10.717879+00:00
-- url     : https://prove2.me/theorems/794f509c-91d4-551f-bfd5-7fd3aba6a5d9
-- title:
--   P2 M Global Theory Wach Tensor  RW surjective 18418cb560b9: P2 M Global Theory Wach Tensor  RW surjective 18418cb560b9
-- statement:
--   The P2 M Global Theory Wach Tensor  RW surjective 18418cb560b9 construction uses the P2 M Global Theory Wach Tensor  RW surjective 18418cb560b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitSumTensorDualOfCrys.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitSumTensorDualOfCrys.lean#L33-L41

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveIffGram
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_0e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixedStatement
import Definitions.hex_34.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDualStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitForOfTie
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPart
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation (LocQuotCrys LocTensorCrys LocDualCrys)
set_option synthInstance.maxHeartbeats 400000
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9 (LL : FinExt l) : Function.Surjective (φRW LL) := by sorry

alias «GlobalTheory».«WachTensor».«φRW_surjective» := P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9
