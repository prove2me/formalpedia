-- Prove2me | Theorems.hex_a2.hex_79.Thm_GlobalTheory_T_isFinite_iff_tateModuleMap_injective_and_isogeny_iff
-- name    : GlobalTheory.T.isFinite_iff_tateModuleMap_injective_and_isogeny_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:53:32.699805+00:00
-- url     : https://prove2.me/theorems/a2793d47-ae48-58bb-b4ca-2e9eca515c46
-- title:
--   T: is Finite iff tate Module Map injective and isogeny iff
-- statement:
--   The T construction uses the is Finite iff tate Module Map injective and isogeny iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIffStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIffStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffTateModuleMapInjectiveAndIsogenyIff
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffTateModuleMapInjectiveAndIsogenyIffStatement
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFinite_iff_tateModuleMap_injective_and_isogeny_iff : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A B : AbVar K) (f : A ⟶ B), (IsFinite f.hom.left ↔ Function.Injective (tmap l A B f)) ∧ (IsIsogeny f ↔ Function.Bijective (vmap l f)) := by sorry
