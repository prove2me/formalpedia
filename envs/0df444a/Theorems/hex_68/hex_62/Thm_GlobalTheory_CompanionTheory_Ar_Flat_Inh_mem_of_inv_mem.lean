-- Prove2me | Theorems.hex_68.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Inh_mem_of_inv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Inh.mem_of_inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:06.289649+00:00
-- url     : https://prove2.me/theorems/6862e81d-34a6-4a97-868b-deae5316ab03
-- title:
--   Inh: mem of inv mem
-- statement:
--   The Inh construction uses the mem of inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L75-L95

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.Inh.mem_of_inv_mem {S : Subalgebra ℤ F} {x : F} (hx : x ≠ 0) (hi : IsIntegral ℤ x) (h : x⁻¹ ∈ S) :
    x ∈ S := by sorry
