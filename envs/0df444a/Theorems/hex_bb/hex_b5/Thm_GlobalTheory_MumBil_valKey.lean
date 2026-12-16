-- Prove2me | Theorems.hex_bb.hex_b5.Thm_GlobalTheory_MumBil_valKey
-- name    : GlobalTheory.MumBil.valKey
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:27:59.236724+00:00
-- url     : https://prove2.me/theorems/bbb58b03-f7a2-57f5-b8c7-45a98b40d143
-- title:
--   Mum Bil: val Key
-- statement:
--   The Mum Bil construction uses the val Key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L224-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L224-L230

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

theorem GlobalTheory.MumBil.valKey {U : Type} [CommGroup U] {r : ℕ} (F G' : Fin r → U) (H : Fin r → Fin r → U) (m n : Fin r → ℤ)
    (hG : ∀ k, G' k = F k) (hH : ∀ k l, H l k = H k l) :
    (∏ k, F k ^ m k) * ∏ k, ((G' k)⁻¹ * ∏ l, H l k ^ n l) ^ m k = ∏ k, ∏ l, H k l ^ (m k * n l) := by sorry
