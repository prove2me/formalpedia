-- Prove2me | Theorems.hex_59.hex_24.Thm_CompanionTheory_RgGu_NR_conjProd
-- name    : CompanionTheory.RgGu.NR.conjProd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:48.864807+00:00
-- url     : https://prove2.me/theorems/592478a5-cb75-513c-9100-802bc25f717b
-- title:
--   NR: conj Prod
-- statement:
--   The NR construction uses the conj Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L163-L166

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open ConjProd

theorem CompanionTheory.RgGu.NR.conjProd (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ConjProd k := by sorry
