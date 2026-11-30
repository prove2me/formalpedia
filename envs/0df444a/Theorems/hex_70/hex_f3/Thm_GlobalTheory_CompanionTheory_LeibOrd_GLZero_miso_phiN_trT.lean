-- Prove2me | Theorems.hex_70.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_miso_phiN_trT
-- name    : GlobalTheory.CompanionTheory.LeibOrd.GLZero.miso_phiN_trT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:21.36659+00:00
-- url     : https://prove2.me/theorems/70f3557f-73f6-5aa6-8a9d-c4f34d32d5cc
-- title:
--   GLZero: miso phi N tr T
-- statement:
--   The GLZero construction uses the miso phi N tr T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L207-L214

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibOrd.GLZero.miso_phiN_trT (ψ : AddChar k Circle) {n : ℕ} (τ : MRep k (n + 1)) (W : Type) [AddCommGroup W] [Module ℂ W] :
    MIso (phiN ψ (⟨τ.V ⊗[ℂ] W, trT τ.ρ W⟩ : MRep k (n + 1)))
      (⟨(phiN ψ τ).V ⊗[ℂ] W, trT (phiN ψ τ).ρ W⟩ : MRep k n) := by sorry
