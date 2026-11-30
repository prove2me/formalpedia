-- Prove2me | Theorems.hex_d3.hex_35.Thm_PositivityTheory_Xgn_AmalgamKernelBound_charpoly_lsmul
-- name    : PositivityTheory.Xgn.AmalgamKernelBound.charpoly_lsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:55:36.640602+00:00
-- url     : https://prove2.me/theorems/d335d96a-c754-5a85-942d-7b591dbb7914
-- title:
--   Amalgam Kernel Bound: charpoly lsmul
-- statement:
--   The Amalgam Kernel Bound construction uses the charpoly lsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L82-L97

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AmalgamKernelBound
open Module

theorem PositivityTheory.Xgn.AmalgamKernelBound.charpoly_lsmul (E : Type) [Field E] [NumberField E] (Λ : Type) [AddCommGroup Λ]
    [Module (𝓞 E) Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (a : 𝓞 E) :
    ((LinearMap.lsmul (𝓞 E) Λ a).restrictScalars ℤ).charpoly =
      (Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly ^ finrank (𝓞 E) Λ := by sorry
