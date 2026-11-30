-- Prove2me | Theorems.hex_b1.hex_54.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_ePG_false_val
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.ePG_false_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:01.106915+00:00
-- url     : https://prove2.me/theorems/b154badd-bfe6-5577-a516-0e980692cdaf
-- title:
--   Cells: e PG false val
-- statement:
--   The Cells construction uses the e PG false val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L91-L92

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.ePG_false_val (I T : ℕ) (y : Fin I) : (ePG I T ⟨false, Fin.castSucc y⟩ : Fin (I + T + 1)).val = y := by sorry
