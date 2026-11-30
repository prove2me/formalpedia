-- Prove2me | Theorems.hex_d1.hex_cc.Thm_GlobalTheory_CompanionTheory_MirFourier_mem_chi_zero
-- name    : GlobalTheory.CompanionTheory.MirFourier.mem_chi_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:16.236796+00:00
-- url     : https://prove2.me/theorems/d1cc25c5-44f8-5b99-b836-06196e81ddfe
-- title:
--   Mir Fourier: mem chi zero
-- statement:
--   The Mir Fourier construction uses the mem chi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L55-L62

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}

theorem GlobalTheory.CompanionTheory.MirFourier.mem_chi_zero {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : AddChar k Circle)
    (τ : Representation ℂ (Mir k (m + 1)) V) {w : V} (hw : w ∈ twKer τ (MirUin k (m + 1)) 1) :
    w ∈ twKer (τ.comp (unipMir k (m + 1))) ⊤ (chiOn k ψ 0 ⊤) := by sorry
