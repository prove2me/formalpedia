-- Prove2me | Theorems.hex_d2.hex_61.Thm_GlobalTheory_CompanionTheory_PhiGpZero_prodGP_unipotent_apply
-- name    : GlobalTheory.CompanionTheory.PhiGpZero.prodGP_unipotent_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:15:29.336179+00:00
-- url     : https://prove2.me/theorems/d2613150-c6a9-5140-9dd0-53bdc0fd4096
-- title:
--   Phi Gp Zero: prod GP unipotent apply
-- statement:
--   The Phi Gp Zero construction uses the prod GP unipotent apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductRankZeroTrivial.lean#L55-L65

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolic
import Definitions.hex_a0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotent
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivial
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem GlobalTheory.CompanionTheory.PhiGpZero.prodGP_unipotent_apply {m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ (GL (Fin (m + 1)) k) V) (τ₁ : Representation ℂ (Mir k 0) W)
    (u : Mir k (m + 1 + 0)) (hu : u ∈ MirUin k (m + 1 + 0))
    (f : cIndSpace (MirabolicParabolic k (m + 1) 0) ((extTensor ρ₁ τ₁).comp (gpProj k (m + 1) 0))) :
    prodGP ρ₁ τ₁ u f = f := by sorry
