-- Prove2me | Theorems.hex_93.hex_31.Thm_GlobalTheory_MumBil_cPoint_sum
-- name    : GlobalTheory.MumBil.cPoint_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:27:46.553614+00:00
-- url     : https://prove2.me/theorems/9331c24c-6334-5cd4-a669-2a017743334e
-- title:
--   Mum Bil: c Point sum
-- statement:
--   The Mum Bil construction uses the c Point sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L109-L111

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

theorem GlobalTheory.MumBil.cPoint_sum (T : Over (Spec (CommRingCat.of R))) {κ : Type} (s : Finset κ) (f : κ → D.X) :
    DVR.cP D T (∑ k ∈ s, f k) = ∏ k ∈ s, DVR.cP D T (f k) := by sorry
