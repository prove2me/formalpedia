-- Prove2me | Theorems.hex_a0.hex_f2.Thm_GlobalTheory_Mum_mem_range_thick_of_finite
-- name    : GlobalTheory.Mum.mem_range_thick_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:57.74551+00:00
-- url     : https://prove2.me/theorems/a0f2f423-65f7-585c-acc4-ecb7acfa1858
-- title:
--   Mum: mem range thick of finite
-- statement:
--   The Mum construction uses the mem range thick of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentOpenInvariantSubscheme.lean#L134-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentOpenInvariantSubscheme.lean#L134-L148

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_4d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnFibresFlatBaseChangeStatement
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisQuotientAffineOpenSpecInvariantsStatement
import Definitions.hex_0a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentOpenInvariantSubscheme
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.mem_range_thick_of_finite {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (ρ : R →+* R')
    (hρ : ρ.Finite) (P : Sp R') (hP : spMap ρ P = closedPoint R) (e : ℕ) :
    P ∈ Set.range (thick R' (maximalIdeal R') e) := by sorry
