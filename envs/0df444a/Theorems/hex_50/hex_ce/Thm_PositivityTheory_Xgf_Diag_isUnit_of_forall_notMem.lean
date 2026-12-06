-- Prove2me | Theorems.hex_50.hex_ce.Thm_PositivityTheory_Xgf_Diag_isUnit_of_forall_notMem
-- name    : PositivityTheory.Xgf.Diag.isUnit_of_forall_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:37:15.730968+00:00
-- url     : https://prove2.me/theorems/50ceb726-d639-5774-84f4-3bbcc53506e7
-- title:
--   Diag: is Unit of forall not Mem
-- statement:
--   The Diag construction uses the is Unit of forall not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L212-L215

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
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
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Diag
open PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R]

theorem PositivityTheory.Xgf.Diag.isUnit_of_forall_notMem (r : R) (h : ∀ M : Ideal R, M.IsMaximal → r ∉ M) : IsUnit r := by sorry
