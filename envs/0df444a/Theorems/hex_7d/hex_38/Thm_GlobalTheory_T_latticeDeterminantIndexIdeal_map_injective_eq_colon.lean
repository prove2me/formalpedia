-- Prove2me | Theorems.hex_7d.hex_38.Thm_GlobalTheory_T_latticeDeterminantIndexIdeal_map_injective_eq_colon
-- name    : GlobalTheory.T.latticeDeterminantIndexIdeal_map_injective_eq_colon
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:52:45.027624+00:00
-- url     : https://prove2.me/theorems/7d38d5e9-d728-57b9-b420-313e65f4904e
-- title:
--   T: lattice Determinant Index Ideal map injective eq colon
-- statement:
--   The T construction uses the lattice Determinant Index Ideal map injective eq colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantIndexIdealMapInjectiveEqColonStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDeterminantIndexIdealMapInjectiveEqColonStatement.lean#L8-L13

import Mathlib
import Definitions.hex_dd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantIndexIdealMapInjectiveEqColon
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeterminantIndexIdealMapInjectiveEqColonStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeDeterminantIndexIdeal_map_injective_eq_colon : ∀ {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V]
    [IsScalarTower (𝓞 F) F V] (p : ℕ) (φ : (Fin p → F) →ₗ[F] V), Function.Injective φ →
    ∀ (L N : Submodule (𝓞 F) (Fin p → F)),
    GlobalTheory.FlatCM.idx F p (L.map (φ.restrictScalars (𝓞 F))) (N.map (φ.restrictScalars (𝓞 F))) =
      (GlobalTheory.IdxTensor.dets F p N).colon (GlobalTheory.IdxTensor.dets F p L : Set F) := by sorry
