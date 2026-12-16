-- Prove2me | Theorems.hex_8e.hex_50.Thm_GlobalTheory_Mum_WeightZero_exists_veryAmpleBy_secB_zero
-- name    : GlobalTheory.Mum.WeightZero.exists_veryAmpleBy_secB_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:39:35.550896+00:00
-- url     : https://prove2.me/theorems/8e507510-c7d2-5dde-b3c9-5a2fdcfa0160
-- title:
--   Weight Zero: exists very Ample By sec B zero
-- statement:
--   The Weight Zero construction uses the exists very Ample By sec B zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVeryAmpleBySecBZero.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVeryAmpleBySecBZero.lean#L70-L85

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_b8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVeryAmpleBySecBZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.WeightZero
open GlobalTheory.ProjSpace GlobalTheory.AbLaw GlobalTheory.Cartier

theorem GlobalTheory.Mum.WeightZero.exists_veryAmpleBy_secB_zero (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (D : DegPre R) (k : ℕ)
    (hk : 4 ≤ k) : ∃ (m : ℕ) (s : Fin (m + 1) → D.SecB k 0), VeryAmpleBy D.P.A.hom _ s := by sorry
