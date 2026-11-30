-- Prove2me | Theorems.hex_bf.hex_2e.Thm_PI_ProdFormulaE_ROpen_isOpen_addSubgroup
-- name    : PI.ProdFormulaE.ROpen.isOpen_addSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:55.056578+00:00
-- url     : https://prove2.me/theorems/bf2e38c0-bf61-4336-87e1-f35312eb2ac0
-- title:
--   ROpen: is Open add Subgroup
-- statement:
--   The ROpen construction uses the is Open add Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/IsOpenAddSubgroup.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/IsOpenAddSubgroup.lean#L10-L13

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen

theorem PI.ProdFormulaE.ROpen.isOpen_addSubgroup {G : Type*} [TopologicalSpace G] [AddCommGroup G] [ContinuousAdd G]
    (H : AddSubgroup G) (U : Set G) (hU : IsOpen U) (h0 : (0 : G) ∈ U) (hUH : U ⊆ H) :
    IsOpen (H : Set G) := by sorry
