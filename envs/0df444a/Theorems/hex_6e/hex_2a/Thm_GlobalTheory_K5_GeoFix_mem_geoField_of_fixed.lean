-- Prove2me | Theorems.hex_6e.hex_2a.Thm_GlobalTheory_K5_GeoFix_mem_geoField_of_fixed
-- name    : GlobalTheory.K5.GeoFix.mem_geoField_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:44:55.838541+00:00
-- url     : https://prove2.me/theorems/6e2af0b2-0937-58e2-8a3e-c8dc96ac8502
-- title:
--   Geo Fix: mem geo Field of fixed
-- statement:
--   The Geo Fix construction uses the mem geo Field of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricFixedMemClosureFiniteAlgZp.lean#L48-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricFixedMemClosureFiniteAlgZp.lean#L48-L70

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoFix
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.GeoFix.mem_geoField_of_fixed (h : IsClo p Ω) (x : Ω) (hx : ∀ g ∈ Ggeo p Ω, g x = x) :
    x ∈ geoField p Ω := by sorry
