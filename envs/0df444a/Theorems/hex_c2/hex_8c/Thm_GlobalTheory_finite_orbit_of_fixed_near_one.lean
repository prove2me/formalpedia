-- Prove2me | Theorems.hex_c2.hex_8c.Thm_GlobalTheory_finite_orbit_of_fixed_near_one
-- name    : GlobalTheory.finite_orbit_of_fixed_near_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:22.799145+00:00
-- url     : https://prove2.me/theorems/c28cb119-5be5-5b3a-a615-f2baa8e1d455
-- title:
--   Global Theory: finite orbit of fixed near one
-- statement:
--   The Global Theory construction uses the finite orbit of fixed near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOrbitSmoothVectorFinite.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOrbitSmoothVectorFinite.lean#L7-L41

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory

theorem GlobalTheory.finite_orbit_of_fixed_near_one {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [Module ℂ V] (ρ : H →* Module.End ℂ V) (K : Subgroup H) (hK : IsCompact (K : Set H)) (x : V)
    (hx : ∃ U ∈ 𝓝 (1 : H), ∀ h ∈ U, h ∈ K → ρ h x = x) : {y | ∃ k ∈ K, ρ k x = y}.Finite := by sorry
