-- Prove2me | Theorems.hex_bd.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_gramShape_f4b6bc3fc7b1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_gramShape_f4b6bc3fc7b1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:41.593315+00:00
-- url     : https://prove2.me/theorems/bd441534-9ba6-5cf0-bb8a-c219cbcef652
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Conj Adapted gram Shape f4b6bc3fc7b1: P2 M Global Theory Companion Theory Hypotheses  Conj Adapted gram Shape f4b6bc3fc7b1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Conj Adapted gram Shape f4b6bc3fc7b1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Conj Adapted gram Shape f4b6bc3fc7b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L148-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L148-L205

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {n m : ℕ} {H P : Matrix (Fin n) (Fin n) ℂ} {Xc Yc : Matrix (Fin n) (Fin m) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_gramShape_f4b6bc3fc7b1 (hH : Hᴴ = H) (hxx : Xcᴴ * H * Xc = 0) (hyy : Ycᴴ * H * Yc = 0) (hxy : Xcᴴ * H * Yc = 1) (h2 : 2 * m ≤ n)
    (colX : ∀ (i : Fin n) (j : Fin m), i.val = j.val → ∀ k, P k i = Xc k j)
    (columnBlock : ∀ (i : Fin n) (j : Fin m), i.val + j.val + 1 = n → ∀ k, P k i = Yc k j)
    (perpX : ∀ i : Fin n, m ≤ i.val → i.val + m < n → (Xcᴴ * H) *ᵥ (fun k => P k i) = 0)
    (perpY : ∀ i : Fin n, m ≤ i.val → i.val + m < n → (Ycᴴ * H) *ᵥ (fun k => P k i) = 0) :
    GramShape m (Pᴴ * H * P) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConjAdapted».«gramShape» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_gramShape_f4b6bc3fc7b1
