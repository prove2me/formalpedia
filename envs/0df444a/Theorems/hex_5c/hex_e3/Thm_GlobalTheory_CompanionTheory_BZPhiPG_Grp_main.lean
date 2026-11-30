-- Prove2me | Theorems.hex_5c.hex_e3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_main
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Grp.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:25:04.6483+00:00
-- url     : https://prove2.me/theorems/5ce3a8ef-4ea6-5c7e-b53e-dcd99f0b4f46
-- title:
--   Grp: main
-- statement:
--   The Grp construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L180-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCellStructureData.lean#L180-L197

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ec.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolic
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Grp

theorem GlobalTheory.CompanionTheory.BZPhiPG.Grp.main : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (hψ : Continuous ψ) (i t : ℕ),
  (MirUin k ((i + 1) + t + 1)).Normal ∧ IsOpen ((mirChar k ψ ((i + 1) + t)).ker : Set (MirUin k ((i + 1) + t + 1))) ∧
    IsClosed (Cl k i t) ∧ (∀ h ∈ HPG k (i + 1) (t + 1), ∀ x ∈ Cl k i t, h * x ∈ Cl k i t) ∧
    (∀ x ∈ Cl k i t, ∀ u ∈ MirUin k ((i + 1) + t + 1), x * u ∈ Cl k i t) ∧
    ∀ L₁ L₂ : Subgroup (Mir k ((i + 1) + t + 1)), L₁ ≤ MirUin k ((i + 1) + t + 1) → L₂ ≤ MirUin k ((i + 1) + t + 1) →
      IsCompact (L₁ : Set (Mir k ((i + 1) + t + 1))) → IsCompact (L₂ : Set (Mir k ((i + 1) + t + 1))) →
      ∃ L : Subgroup (Mir k ((i + 1) + t + 1)), L ≤ MirUin k ((i + 1) + t + 1) ∧ IsCompact (L : Set (Mir k ((i + 1) + t + 1))) ∧
        L₁ ≤ L ∧ L₂ ≤ L := by sorry
