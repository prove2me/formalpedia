-- Prove2me | Theorems.hex_67.hex_24.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_mulVec_sum_smul
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.mulVec_sum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:00:04.196179+00:00
-- url     : https://prove2.me/theorems/67249ffc-7361-589c-89e6-74b58be1c50d
-- title:
--   Frame: mul Vec sum smul
-- statement:
--   The Frame construction uses the mul Vec sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L125-L128

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.Frame.mulVec_sum_smul (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) (v : Fin n → Fin n → ℂ) :
    M *ᵥ (∑ j, a j • v j) = ∑ j, a j • (M *ᵥ v j) := by sorry
