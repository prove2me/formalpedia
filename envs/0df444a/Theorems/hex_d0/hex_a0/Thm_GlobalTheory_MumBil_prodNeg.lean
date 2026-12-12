-- Prove2me | Theorems.hex_d0.hex_a0.Thm_GlobalTheory_MumBil_prodNeg
-- name    : GlobalTheory.MumBil.prodNeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:52:08.390192+00:00
-- url     : https://prove2.me/theorems/d0a0ab5d-0a97-501b-add2-bb6a71c195be
-- title:
--   Mum Bil: prod Neg
-- statement:
--   The Mum Bil construction uses the prod Neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L68-L70

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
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
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.MumBil.prodNeg {K : Type} [Fintype K] {U : Type} [CommGroup U] (f : K → U) (ε : K → ℤ) :
    ∏ k, f k ^ (-ε k) = (∏ k, f k ^ ε k)⁻¹ := by sorry
