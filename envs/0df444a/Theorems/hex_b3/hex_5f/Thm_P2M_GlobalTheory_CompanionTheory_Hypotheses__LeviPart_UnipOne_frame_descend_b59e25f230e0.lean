-- Prove2me | Theorems.hex_b3.hex_5f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_descend_b59e25f230e0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_descend_b59e25f230e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:59.935332+00:00
-- url     : https://prove2.me/theorems/b35f207c-e8c2-5ad1-9ac0-b5042dc3c8f4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame descend b59e25f230e0: P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame descend b59e25f230e0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame descend b59e25f230e0 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame descend b59e25f230e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L155-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L155-L185

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_a6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemUnipOfArchFrame
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_descend_b59e25f230e0 {R' : Type*} [CommRing R'] {n m : ℕ} (f : R' →+* ℂ) (hf : Function.Bijective f)
    (M : Matrix (Fin n) (Fin n) R') (X' : Matrix (Fin n) (Fin m) R') (Rw : Matrix (Fin m) (Fin n) R')
    (Pn : Fin m → Fin m → Prop) (Pr : Fin m → Prop)
    (h : ∃ N : Matrix (Fin m) (Fin m) ℂ, M.map f * X'.map f = X'.map f + X'.map f * N ∧ (∀ i j, N i j ≠ 0 → Pn i j) ∧
      ∀ v : Fin n → ℂ, (∀ i, Pr i → (Rw.map f *ᵥ v) i = 0) →
        ∃ a : Fin m → ℂ, (∀ i, a i ≠ 0 → Pr i) ∧ M.map f *ᵥ v - v = X'.map f *ᵥ a) :
    ∃ N : Matrix (Fin m) (Fin m) R', M * X' = X' + X' * N ∧ (∀ i j, N i j ≠ 0 → Pn i j) ∧
      ∀ v : Fin n → R', (∀ i, Pr i → (Rw *ᵥ v) i = 0) →
        ∃ a : Fin m → R', (∀ i, a i ≠ 0 → Pr i) ∧ M *ᵥ v - v = X' *ᵥ a := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UnipOne».«frame_descend» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_descend_b59e25f230e0
