-- Prove2me | Theorems.hex_63.hex_fc.Thm_PositivityTheory_Xgn_AmalgamKernelBound_det_lsmul
-- name    : PositivityTheory.Xgn.AmalgamKernelBound.det_lsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:46.948338+00:00
-- url     : https://prove2.me/theorems/63fc5d01-616d-5a70-b03e-071f87fb15f1
-- title:
--   Amalgam Kernel Bound: det lsmul
-- statement:
--   The Amalgam Kernel Bound construction uses the det lsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L29-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankNormBound.lean#L29-L80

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

theorem PositivityTheory.Xgn.AmalgamKernelBound.det_lsmul (E : Type) [Field E] [NumberField E] (Λ : Type) [AddCommGroup Λ]
    [Module (𝓞 E) Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (a : 𝓞 E) :
    LinearMap.det ((LinearMap.lsmul (𝓞 E) Λ a).restrictScalars ℤ) =
      Algebra.norm ℤ a ^ finrank (𝓞 E) Λ := by sorry
