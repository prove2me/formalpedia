-- Prove2me | Theorems.hex_ac.hex_a7.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_diag_of_commute
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.diag_of_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:02:55.310428+00:00
-- url     : https://prove2.me/theorems/aca70f7e-040b-5981-b002-d0892e2a9a6c
-- title:
--   Frame: diag of commute
-- statement:
--   The Frame construction uses the diag of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L169-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L169-L181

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

theorem GlobalTheory.CompanionTheory.LocVan.Frame.diag_of_commute (M : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ) (hl : Function.Injective l)
    (h : M * Matrix.diagonal l = Matrix.diagonal l * M) :
    M = Matrix.diagonal fun i => M i i := by sorry
