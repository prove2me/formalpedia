-- Prove2me | Theorems.hex_7e.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_conj_frame_0b5f409bf032
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_conj_frame_0b5f409bf032
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:51.202538+00:00
-- url     : https://prove2.me/theorems/7e62bdd8-9451-5de8-860e-0356c9267ac7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One conj frame 0b5f409bf032: P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One conj frame 0b5f409bf032
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One conj frame 0b5f409bf032 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One conj frame 0b5f409bf032 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L45-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L45-L153

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_a6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemUnipOfArchFrame
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntries
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_74.hex_41.Thm_GlobalTheory_VolPairExists_conj_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_conj_frame_0b5f409bf032 {n m l d : ℕ} (hnm : 2 * m ≤ n) (hld : l + d ≤ m) (P Pinv N₀ : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * Pinv = 1) (hP' : Pinv * P = 1) (Xc : Matrix (Fin n) (Fin m) ℂ)
    (hX : ∀ (i : Fin n) (j : Fin m), i.val = j.val → ∀ k, P k i = Xc k j) (R : Matrix (Fin m) (Fin n) ℂ)
    (hR : ∀ (i : Fin m) (b : Fin n), (R * P) i b = if b.val + i.val + 1 = n then 1 else 0)
    (hN : ∀ a b, N₀ a b ≠ 0 → ∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = n ∨ e + l = n) ∧ a.val < e ∧ e ≤ b.val) :
    ∃ N : Matrix (Fin m) (Fin m) ℂ, (P * (1 + N₀) * Pinv) * Xc = Xc + Xc * N ∧
      (∀ i j, N i j ≠ 0 → ∃ e : ℕ, (e = l ∨ e = l + d) ∧ i.val < e ∧ e ≤ j.val) ∧
      ∀ v : Fin n → ℂ, (∀ i : Fin m, i.val < l + d → (R *ᵥ v) i = 0) →
        ∃ a : Fin m → ℂ, (∀ i, a i ≠ 0 → i.val < l + d) ∧ (P * (1 + N₀) * Pinv) *ᵥ v - v = Xc *ᵥ a := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UnipOne».«conj_frame» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_conj_frame_0b5f409bf032
