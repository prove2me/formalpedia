-- Prove2me | Theorems.hex_93.hex_a6.Thm_GlobalTheory_CompanionTheory_MirFourier_mem_chi_row
-- name    : GlobalTheory.CompanionTheory.MirFourier.mem_chi_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:16.720144+00:00
-- url     : https://prove2.me/theorems/93a6190d-9027-54d1-a143-750498b1ef65
-- title:
--   Mir Fourier: mem chi row
-- statement:
--   The Mir Fourier construction uses the mem chi row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L64-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipMir.lean#L64-L92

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

theorem GlobalTheory.CompanionTheory.MirFourier.mem_chi_row {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : AddChar k Circle)
    (τ : Representation ℂ (Mir k (m + 1)) V) (g : GL (Fin (m + 1)) k) {w : V}
    (hw : w ∈ twKer τ (MirUin k (m + 1)) (mirChar k ψ m)) :
    τ (levi k (m + 1) g⁻¹) w ∈ twKer (τ.comp (unipMir k (m + 1))) ⊤
      (chiOn k ψ (fun j => (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j) ⊤) := by sorry
