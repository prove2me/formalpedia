-- Prove2me | Theorems.hex_b5.hex_01.Thm_GlobalTheory_IotaDet_exists_unique_wedge_map
-- name    : GlobalTheory.IotaDet.exists_unique_wedge_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:55.293138+00:00
-- url     : https://prove2.me/theorems/b501f66e-a5b1-571e-9f75-eae012e9f720
-- title:
--   Iota Det: exists unique wedge map
-- statement:
--   The Iota Det construction uses the exists unique wedge map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L50-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L50-L164

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.exists_unique_wedge_map : ∀ (C : Type) [Field C] (V W : Type) [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
    [FiniteDimensional C V] [FiniteDimensional C W] (N : ℕ), Module.finrank C V = N →
    ∀ (α : V →ₗ[C] W) (β : W →ₗ[C] V), LinearMap.ker α = LinearMap.range β →
    LinearMap.ker β = LinearMap.range α → ∀ (a : ℕ), a = Module.finrank C (LinearMap.range β) →
    (∃! ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, ∀ (x : Fin N → V) (y : Fin N → W),
        (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
        ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y) ∧
    ∀ ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, (∀ (x : Fin N → V) (y : Fin N → W),
        (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
        ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y) → Function.Bijective ι := by sorry
