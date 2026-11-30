-- Prove2me | Theorems.hex_71.hex_d9.Thm_PositivityTheory_Xgn_mem_of_fixed_by_automorphisms
-- name    : PositivityTheory.Xgn.mem_of_fixed_by_automorphisms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:32.316287+00:00
-- url     : https://prove2.me/theorems/71d92cfe-fd05-40a6-8a1b-9d61103af6d8
-- title:
--   Xgn: mem of fixed by automorphisms
-- statement:
--   The Xgn construction uses the mem of fixed by automorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MemOfFixedByAutomorphisms.lean#L43-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MemOfFixedByAutomorphisms.lean#L43-L88

import Mathlib
import Mathlib
import Definitions.hex_11.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfFixedByAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem PositivityTheory.Xgn.mem_of_fixed_by_automorphisms : ∀ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F → (∀ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) → g c = c) → c ∈ F := by sorry
