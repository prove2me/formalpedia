-- Prove2me | Theorems.hex_b8.hex_4d.Thm_GlobalTheory_AV_AbVar_lev_linearMap_eq
-- name    : GlobalTheory.AV.AbVar.lev_linearMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:06:54.142202+00:00
-- url     : https://prove2.me/theorems/b84ddfdf-3865-5dae-8ae6-4e37ba4ebd96
-- title:
--   Ab Var: lev linear Map eq
-- statement:
--   The Ab Var construction uses the lev linear Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantIffFrobeniusCommute.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantIffFrobeniusCommute.lean#L48-L51

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
import Definitions.hex_00.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPowerStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantIffFrobeniusCommute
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
variable {K : Type} [Field K] [Fintype K]
local notation "Fr" K => FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.AV.AbVar.lev_linearMap_eq {A B : AbVar K} (φ : Tl l A →ₗ[ℤ_[l]] Tl l B) {u v : Tl l A} {n : ℕ}
    (h : u.lev n = v.lev n) : (φ u).lev n = (φ v).lev n := by sorry
