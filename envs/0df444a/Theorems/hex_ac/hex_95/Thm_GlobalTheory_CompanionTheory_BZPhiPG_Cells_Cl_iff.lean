-- Prove2me | Theorems.hex_ac.hex_95.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_Cl_iff
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.Cl_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:25:01.756954+00:00
-- url     : https://prove2.me/theorems/ac95bbf6-e524-5f0f-a5f9-dbd0f01701fb
-- title:
--   Cells: Cl iff
-- statement:
--   The Cells construction uses the Cl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L218-L224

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.Cl_iff (i t : ℕ) (p : Mir k ((i + 1) + t + 1)) : p ∈ Cl k i t ↔ ∀ c : Fin ((i + 1) + t + 1), c.val < i + 1 →
    (mirabolicProjection k _ p⁻¹ : GL (Fin ((i + 1) + t + 1)) k).val (Fin.last ((i + 1) + t)) c = 0 := by sorry
