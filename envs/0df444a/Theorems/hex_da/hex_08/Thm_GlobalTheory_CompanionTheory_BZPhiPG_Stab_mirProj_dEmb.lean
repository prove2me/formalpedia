-- Prove2me | Theorems.hex_da.hex_08.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Stab_mirProj_dEmb
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Stab.mirProj_dEmb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:34:49.254178+00:00
-- url     : https://prove2.me/theorems/da0812d5-6346-5ddb-b812-6603cbbb1304
-- title:
--   Stab: mir Proj d Emb
-- statement:
--   The Stab construction uses the mir Proj d Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellDoubleCosetUniqueness.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellDoubleCosetUniqueness.lean#L47-L50

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_e5.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellDoubleCosetUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Stab
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Stab.mirProj_dEmb (i t : ℕ) (d : Fin (t + 1) → k) : mirabolicProjection k _ (dEmb k i t d) = 1 := by sorry
