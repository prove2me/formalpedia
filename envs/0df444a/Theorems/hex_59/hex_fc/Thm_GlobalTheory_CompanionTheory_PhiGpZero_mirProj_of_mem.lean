-- Prove2me | Theorems.hex_59.hex_fc.Thm_GlobalTheory_CompanionTheory_PhiGpZero_mirProj_of_mem
-- name    : GlobalTheory.CompanionTheory.PhiGpZero.mirProj_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:15:26.16341+00:00
-- url     : https://prove2.me/theorems/59fc46d1-a192-55a7-9d72-f333473d1ba5
-- title:
--   Phi Gp Zero: mir Proj of mem
-- statement:
--   The Phi Gp Zero construction uses the mir Proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L25-L30

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolic
import Definitions.hex_a0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotent
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiGpZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.PhiGpZero.mirProj_of_mem (n : ℕ) (u : Mir k n) (hu : u ∈ MirUin k n) : mirabolicProjection k n u = 1 := by sorry
