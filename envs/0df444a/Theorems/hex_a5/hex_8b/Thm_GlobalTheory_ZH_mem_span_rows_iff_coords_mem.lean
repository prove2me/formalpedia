-- Prove2me | Theorems.hex_a5.hex_8b.Thm_GlobalTheory_ZH_mem_span_rows_iff_coords_mem
-- name    : GlobalTheory.ZH.mem_span_rows_iff_coords_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:30:33.575127+00:00
-- url     : https://prove2.me/theorems/a58bebf3-b0c9-5880-bf25-9e95a751a6ae
-- title:
--   ZH: mem span rows iff coords mem
-- statement:
--   The ZH construction uses the mem span rows iff coords mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MemSpanRowsIffCoordsMem.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MemSpanRowsIffCoordsMem.lean#L10-L27

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_cc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsIffCoordsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.mem_span_rows_iff_coords_mem {o Ω J : Type} [CommRing o] [Field Ω] [Algebra o Ω] [Fintype J]
    [DecidableEq J] (A : Subalgebra o Ω) {b : Matrix J J Ω} (hb : b.det ≠ 0) (u : J → Ω) :
    u ∈ Submodule.span A (Set.range b) ↔ ∀ i, Matrix.vecMul u b⁻¹ i ∈ A := by sorry
