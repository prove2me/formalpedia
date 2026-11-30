-- Prove2me | Theorems.hex_67.hex_64.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdelicScalarMultiplier_simLevel_mono
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:18.703116+00:00
-- url     : https://prove2.me/theorems/67648c8b-604b-4eff-856a-23b962854e65
-- title:
--   Adelic Scalar Multiplier: sim Level mono
-- statement:
--   The Adelic Scalar Multiplier construction uses the sim Level mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/AdelicScalarMultiplier.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/AdelicScalarMultiplier.lean#L220-L227

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier

theorem GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel_mono {E : Type} [Field E] [NumberField E]
    {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
    [Module (𝓞 E) W] (h : LinearMap.BilinMap ℚ W E) (ξ : E) (Λ : Submodule (𝓞 E) W)
    {I J : Ideal (𝓞 E)} (hIJ : I ≤ J) : simLevel h ξ Λ I ≤ simLevel h ξ Λ J := by sorry
