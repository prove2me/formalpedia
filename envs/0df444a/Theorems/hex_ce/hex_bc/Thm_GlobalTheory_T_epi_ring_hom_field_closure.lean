-- Prove2me | Theorems.hex_ce.hex_bc.Thm_GlobalTheory_T_epi_ring_hom_field_closure
-- name    : GlobalTheory.T.epi_ring_hom_field_closure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:18:21.131924+00:00
-- url     : https://prove2.me/theorems/cebcc6d8-14b4-469f-bf48-83b268a29e0c
-- title:
--   T: epi ring hom field closure
-- statement:
--   The T construction uses the epi ring hom field closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpiRingHomFieldClosureStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpiRingHomFieldClosureStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosure
import Mathlib
import Definitions.hex_77.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.epi_ring_hom_field_closure : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F), (∀ (T : Type) [CommRing T] (g₁ g₂ : F →+* T), g₁.comp β = g₂.comp β → g₁ = g₂) → Subfield.closure (Set.range β) = ⊤ := by sorry
