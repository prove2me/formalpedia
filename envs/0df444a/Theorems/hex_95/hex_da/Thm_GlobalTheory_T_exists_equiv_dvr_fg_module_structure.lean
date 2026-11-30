-- Prove2me | Theorems.hex_95.hex_da.Thm_GlobalTheory_T_exists_equiv_dvr_fg_module_structure
-- name    : GlobalTheory.T.exists_equiv_dvr_fg_module_structure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:16:18.243654+00:00
-- url     : https://prove2.me/theorems/95da8f44-c041-5f49-985c-dca7a1378a35
-- title:
--   T: exists equiv dvr fg module structure
-- statement:
--   The T construction uses the exists equiv dvr fg module structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivDvrFgModuleStructureStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivDvrFgModuleStructureStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivDvrFgModuleStructure
import Mathlib
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivDvrFgModuleStructureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_equiv_dvr_fg_module_structure : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M], ∃ (n m : ℕ) (e : Fin m → ℕ), Nonempty (M ≃ₗ[O] (Fin n → O) × ((i : Fin m) → O ⧸ IsLocalRing.maximalIdeal O ^ e i)) := by sorry
