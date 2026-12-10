-- Prove2me | Theorems.hex_bb.hex_c0.Thm_GlobalTheory_LiftSys_SqZeroDiff_der_val
-- name    : GlobalTheory.LiftSys.SqZeroDiff.der_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:52:49.721065+00:00
-- url     : https://prove2.me/theorems/bbc0c7cc-8939-5773-935b-83168036876b
-- title:
--   Sq Zero Diff: der val
-- statement:
--   The Sq Zero Diff construction uses the der val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftsSqZeroClassifiedByDifferentials.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftsSqZeroClassifiedByDifferentials.lean#L160-L162

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftsSqZeroClassifiedByDifferentials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftSys GlobalTheory.LiftSys.SqZeroDiff
variable {R R₀ B B₀ B' : Type} [CommRing R] [CommRing R₀] [CommRing B] [Algebra R B]
  [CommRing B₀] [Algebra R₀ B₀] [CommRing B'] [Algebra R B']
variable {I : Ideal R} {π : R →+* R₀} {p : B →+* B₀} {α : B →ₐ[R] B'}

theorem GlobalTheory.LiftSys.SqZeroDiff.der_val (h : Setup I π p α) (hπ : Function.Surjective π) (β : B →ₐ[R] B')
    (hβ : ∀ b, α b - β b ∈ I.map (algebraMap R B')) (b : B) : (der h hπ β hβ (p b)).val = α b - β b := by sorry
