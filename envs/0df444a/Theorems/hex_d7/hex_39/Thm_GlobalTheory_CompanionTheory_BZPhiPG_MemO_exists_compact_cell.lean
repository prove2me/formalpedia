-- Prove2me | Theorems.hex_d7.hex_39.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemO_exists_compact_cell
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.MemO.exists_compact_cell
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:37.397866+00:00
-- url     : https://prove2.me/theorems/d7393fb9-49ca-57db-8220-1d3fed9ad1f3
-- title:
--   Mem O: exists compact cell
-- statement:
--   The Mem O construction uses the exists compact cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationInduced.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationInduced.lean#L29-L51

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_e3.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylConjParabolicProjStatement
import Definitions.hex_72.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFactorizationCharacterTrivialStatement
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMulVecChangeModulusStatement
import Definitions.hex_5f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoinvariantLeviActionStatement
import Definitions.hex_d7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentCharacterTrivialStatement
import Definitions.hex_23.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharactersProductOneStatement
import Definitions.hex_a7.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceOrbitCoefficientStatement
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportCompactModParabolicOffClosedStatement
import Definitions.hex_7e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellAltBis
import Definitions.hex_ad.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellDoubleCosetUniquenessStatement
import Definitions.hex_bf.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInduced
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.MemO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.MemO.exists_compact_cell (i t : ℕ) (C : Set (Mir k ((i + 1) + t + 1))) (hC : IsCompact C) (hCl : ∀ c ∈ C, c ∉ Cl k i t) :
    ∃ N : Set (Mir k ((i + 1) + t)), IsCompact N ∧ ∀ c ∈ C, ∃ h ∈ HPG k (i + 1) (t + 1), ∃ (d : Fin (t + 1) → k), ∃ m ∈ N,
      c = h * dEmb k i t d * wEl k i t * sEmb k ((i + 1) + t) m := by sorry
