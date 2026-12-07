-- Prove2me | Theorems.hex_8e.hex_55.Thm_GlobalTheory_T_compact_orbit_smooth_vector_finite
-- name    : GlobalTheory.T.compact_orbit_smooth_vector_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:07:55.376077+00:00
-- url     : https://prove2.me/theorems/8e556e9d-2f58-5888-8014-8253f7ee532d
-- title:
--   T: compact orbit smooth vector finite
-- statement:
--   The T construction uses the compact orbit smooth vector finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOrbitSmoothVectorFiniteStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOrbitSmoothVectorFiniteStatement.lean#L7-L10

import Mathlib
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFinite
import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_0b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_orbit_smooth_vector_finite : ∀ {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V]
    [Module ℂ V] (ρ : H →* Module.End ℂ V) (K : Subgroup H) (hK : IsCompact (K : Set H)) (x : V)
    (hx : ∃ U ∈ 𝓝 (1 : H), ∀ h ∈ U, h ∈ K → ρ h x = x), {y | ∃ k ∈ K, ρ k x = y}.Finite := by sorry
