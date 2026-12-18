-- Prove2me | Theorems.hex_cd.hex_eb.Thm_GlobalTheory_AV_AbVar_isFinite_iff_tmap_injective_and_isIsogeny_iff_vmap_bijective
-- name    : GlobalTheory.AV.AbVar.isFinite_iff_tmap_injective_and_isIsogeny_iff_vmap_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:25:40.186909+00:00
-- url     : https://prove2.me/theorems/cdeb8ffc-9729-56a3-9225-9402e54c95b8
-- title:
--   Ab Var: is Finite iff tmap injective and is Isogeny iff vmap bijective
-- statement:
--   The Ab Var construction uses the is Finite iff tmap injective and is Isogeny iff vmap bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIff.lean#L121-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffTateModuleMapInjectiveAndIsogenyIff.lean#L121-L134

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Definitions.hex_b0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHomStatement
import Definitions.hex_bf.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvarietyStatement
import Definitions.hex_e2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogenyStatement
import Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEqStatement
import Definitions.hex_7a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDimStatement
import Definitions.hex_9e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffTateModuleMapInjectiveAndIsogenyIff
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
open IsogTate

theorem GlobalTheory.AV.AbVar.isFinite_iff_tmap_injective_and_isIsogeny_iff_vmap_bijective : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime],
    (l : K) ≠ 0 → ∀ (A B : AbVar K) (f : A ⟶ B),
    (IsFinite f.hom.left ↔ Function.Injective (tmap l A B f)) ∧ (IsIsogeny f ↔ Function.Bijective (vmap l f)) := by sorry
