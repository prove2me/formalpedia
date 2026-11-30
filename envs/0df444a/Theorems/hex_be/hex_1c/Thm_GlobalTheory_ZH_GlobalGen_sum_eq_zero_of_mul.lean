-- Prove2me | Theorems.hex_be.hex_1c.Thm_GlobalTheory_ZH_GlobalGen_sum_eq_zero_of_mul
-- name    : GlobalTheory.ZH.GlobalGen.sum_eq_zero_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:46:45.556051+00:00
-- url     : https://prove2.me/theorems/be1c2e79-aa79-531a-8a33-919508b5d2f5
-- title:
--   Global Gen: sum eq zero of mul
-- statement:
--   The Global Gen construction uses the sum eq zero of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L15-L20

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen

theorem GlobalTheory.ZH.GlobalGen.sum_eq_zero_of_mul {A o : Type} [AddGroup A] [Fintype A] [CommRing o] [IsDomain o] (ψ : A → o)
    (h : ∀ a b, ψ (a + b) = ψ a * ψ b) {a : A} (ha : ψ a ≠ 1) : ∑ b, ψ b = 0 := by sorry
