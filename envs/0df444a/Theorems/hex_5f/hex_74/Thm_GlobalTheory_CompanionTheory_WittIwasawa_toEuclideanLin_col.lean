-- Prove2me | Theorems.hex_5f.hex_74.Thm_GlobalTheory_CompanionTheory_WittIwasawa_toEuclideanLin_col
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.toEuclideanLin_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:11.336254+00:00
-- url     : https://prove2.me/theorems/5f749ba1-63bd-5941-9e0c-4923b15ae7a9
-- title:
--   Witt Iwasawa: to Euclidean Lin col
-- statement:
--   The Witt Iwasawa construction uses the to Euclidean Lin col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L110-L113

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {n : ℕ} {κ : Type*}

theorem GlobalTheory.CompanionTheory.WittIwasawa.toEuclideanLin_col (M : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) κ ℂ) (a : κ) :
    Matrix.toEuclideanLin M (col A a) = col (M * A) a := by sorry
