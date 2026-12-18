-- Prove2me | Theorems.hex_d4.hex_9e.Thm_GlobalTheory_GroupBplus_Aff_pow_eq_one_iff_left
-- name    : GlobalTheory.GroupBplus.Aff.pow_eq_one_iff_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:30.777484+00:00
-- url     : https://prove2.me/theorems/d49ed30c-f4fd-5b43-82bf-a82af1bb9f9b
-- title:
--   Aff: pow eq one iff left
-- statement:
--   The Aff construction uses the pow eq one iff left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean#L30-L38

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_e1.Thm_GlobalTheory_TorsionSection_pow_eq_one_iff_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}

theorem GlobalTheory.GroupBplus.Aff.pow_eq_one_iff_left (B : Type) [CommRing B] [Algebra R B] (x : SpAlg R B ⟶ G) :
    x ^ N = 1 ↔ x.left ≫ ((𝟙 G) ^ N : G ⟶ G).left = spMap (algebraMap R B) ≫ η[G].left := by sorry
