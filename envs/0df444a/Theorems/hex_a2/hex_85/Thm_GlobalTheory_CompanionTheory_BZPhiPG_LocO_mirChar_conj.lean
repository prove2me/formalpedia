-- Prove2me | Theorems.hex_a2.hex_85.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_mirChar_conj
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.LocO.mirChar_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:41.827661+00:00
-- url     : https://prove2.me/theorems/a2857a8c-f2c4-5a86-bf10-5de9d5369445
-- title:
--   Loc O: mir Char conj
-- statement:
--   The Loc O construction uses the mir Char conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesOpenCell.lean#L240-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesOpenCell.lean#L240-L256

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.MirFourier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.LocO.mirChar_conj (ψ : AddChar k Circle) (i t : ℕ) (m : Mir k ((i + 1) + t)) (c : Fin (i + 1) → k) (d : Fin (t + 1) → k)
    (l : MirUin k ((i + 1) + t + 1))
    (hl : (l : Mir k ((i + 1) + t + 1)) = (wEl k i t * sEmb k ((i + 1) + t) m)⁻¹ * vEl k i t (ap i t c d) *
      (wEl k i t * sEmb k ((i + 1) + t) m)) :
    mirChar k ψ ((i + 1) + t) l = Circle.toUnits (ψ (c (Fin.last i))) := by sorry
