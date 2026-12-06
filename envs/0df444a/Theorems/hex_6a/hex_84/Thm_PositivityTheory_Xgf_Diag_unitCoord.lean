-- Prove2me | Theorems.hex_6a.hex_84.Thm_PositivityTheory_Xgf_Diag_unitCoord
-- name    : PositivityTheory.Xgf.Diag.unitCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:36:17.052874+00:00
-- url     : https://prove2.me/theorems/6a84a8ad-40cc-58df-9cb8-c1f6b6a1799d
-- title:
--   Diag: unit Coord
-- statement:
--   The Diag construction uses the unit Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L236-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L236-L293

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

theorem PositivityTheory.Xgf.Diag.unitCoord [Finite (MaximalSpectrum R)] {n : ℕ} (x : Fin (n + 1) → R)
    (hx : ∀ M : Ideal R, M.IsMaximal → ∃ i, x i ∉ M) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit B.det ∧ IsUnit ((x ᵥ* B) 0) := by sorry
