-- Prove2me | Theorems.hex_81.hex_b9.Thm_GlobalTheory_ThetaGeneric_exists_th_ne_zero
-- name    : GlobalTheory.ThetaGeneric.exists_th_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:11.867367+00:00
-- url     : https://prove2.me/theorems/81b98873-a152-50fc-826f-aa03b82eb514
-- title:
--   Theta Generic: exists th ne zero
-- statement:
--   The Theta Generic construction uses the exists th ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThNeZero.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThNeZero.lean#L14-L17

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_0b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedOverring
import Definitions.hex_63.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaGeneric

theorem GlobalTheory.ThetaGeneric.exists_th_ne_zero : Laws → Laws2 → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (K : Type) [Field K] [CharZero K] (yK : S.R →+* K), ∃ a : S.Gam, yK ⟨S.th a, S.th_mem a⟩ ≠ 0 := by sorry
