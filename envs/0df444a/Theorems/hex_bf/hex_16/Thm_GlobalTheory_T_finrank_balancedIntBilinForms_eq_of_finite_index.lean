-- Prove2me | Theorems.hex_bf.hex_16.Thm_GlobalTheory_T_finrank_balancedIntBilinForms_eq_of_finite_index
-- name    : GlobalTheory.T.finrank_balancedIntBilinForms_eq_of_finite_index
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:02:38.845502+00:00
-- url     : https://prove2.me/theorems/bf16392d-7db3-5d30-bac6-33929e521596
-- title:
--   T: finrank balanced Int Bilin Forms eq of finite index
-- statement:
--   The T construction uses the finrank balanced Int Bilin Forms eq of finite index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsEqOfFiniteIndexStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsEqOfFiniteIndexStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndex
import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_c9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndexStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_balancedIntBilinForms_eq_of_finite_index : ∀ {O : Type} [CommRing O] (bar : O → O) (X Y : Type) [AddCommGroup X] [Module O X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] [Module O Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] (f : Y →ₗ[O] X) (m : ℕ), 0 < m → Function.Injective f → (∀ x : X, m • x ∈ LinearMap.range f) → Module.finrank ℤ (GlobalTheory.BalRank.balBil bar Y) = Module.finrank ℤ (GlobalTheory.BalRank.balBil bar X) := by sorry
