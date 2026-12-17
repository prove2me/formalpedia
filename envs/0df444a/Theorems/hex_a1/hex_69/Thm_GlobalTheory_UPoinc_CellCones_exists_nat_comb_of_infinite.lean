-- Prove2me | Theorems.hex_a1.hex_69.Thm_GlobalTheory_UPoinc_CellCones_exists_nat_comb_of_infinite
-- name    : GlobalTheory.UPoinc.CellCones.exists_nat_comb_of_infinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:16:46.145513+00:00
-- url     : https://prove2.me/theorems/a169d148-4052-5c6b-83dc-262dbebdd8f0
-- title:
--   Cell Cones: exists nat comb of infinite
-- statement:
--   The Cell Cones construction uses the exists nat comb of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesPolarizedFanLevelStructure.lean#L37-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesPolarizedFanLevelStructure.lean#L37-L97

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
import Definitions.hex_82.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsPosCombinationDefiniteSumStatement
import Definitions.hex_9a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesPolarizedFanLevelStructure
import Theorems.hex_fb.hex_11.Thm_GlobalTheory_Poinc_Cells_exists_nat_comb_of_infinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan GlobalTheory.LocM
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.CellCones

theorem GlobalTheory.UPoinc.CellCones.exists_nat_comb_of_infinite {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X]
    [Module O X] [Module.Finite O X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCone bar φ γ)
    {b' b₀ : LinearMap.BilinForm ℤ X} (hb' : b' ∈ balForms bar X) (hb₀ : b₀ ∈ balForms bar X)
    {s : Set ℕ} (hs : s.Infinite)
    (hk : ∀ n ∈ s, ∃ (k : ℕ) (cf : Fin m → ℕ), 0 < k ∧ k • (n • b' + b₀) = ∑ j, cf j • γ j) :
    ∃ cf : Fin m → ℕ, b' = ∑ j, cf j • γ j := by sorry
