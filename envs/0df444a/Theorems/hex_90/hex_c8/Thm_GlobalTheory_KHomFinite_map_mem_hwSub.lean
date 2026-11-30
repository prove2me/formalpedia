-- Prove2me | Theorems.hex_90.hex_c8.Thm_GlobalTheory_KHomFinite_map_mem_hwSub
-- name    : GlobalTheory.KHomFinite.map_mem_hwSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:14:50.543513+00:00
-- url     : https://prove2.me/theorems/90c81c75-0bbf-5f16-9552-b383433dc9e3
-- title:
--   KHom Finite: map mem hw Sub
-- statement:
--   The KHom Finite construction uses the map mem hw Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalForallMapMem.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteDimensionalForallMapMem.lean#L26-L35

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.KHomFinite

theorem GlobalTheory.KHomFinite.map_mem_hwSub {p q : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (act' : Mat p q →ₗ[ℂ] Module.End ℂ V')
    (φ : V →ₗ[ℂ] V') (hφ : ∀ Z, IsKC Z → ∀ v, φ (act Z v) = act' Z (φ v))
    (μ : Ix p q → ℚ) (v : V) (hv : v ∈ hwSub act μ) : φ v ∈ hwSub act' μ := by sorry
