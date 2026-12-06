-- Prove2me | Theorems.hex_6f.hex_84.Thm_PositivityTheory_Xgf_exists_unit_value_skew_hermitian
-- name    : PositivityTheory.Xgf.exists_unit_value_skew_hermitian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:46.13321+00:00
-- url     : https://prove2.me/theorems/6f847ca4-ee19-5269-b1f1-f716755b09af
-- title:
--   Xgf: exists unit value skew hermitian
-- statement:
--   The Xgf construction uses the exists unit value skew hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L116-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L116-L204

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory.Xgf.Aniso

theorem PositivityTheory.Xgf.exists_unit_value_skew_hermitian : ∀ (R : Type) [CommRing R] [StarRing R] [Finite (MaximalSpectrum R)] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (G : Matrix I I R), Gᴴ = -G → IsUnit G.det → (∀ m : Ideal R, m.IsMaximal → ∃ a : R, a - star a ∉ m) → ∃ x : I → R, IsUnit (x ⬝ᵥ G.mulVec (star x)) := by sorry
