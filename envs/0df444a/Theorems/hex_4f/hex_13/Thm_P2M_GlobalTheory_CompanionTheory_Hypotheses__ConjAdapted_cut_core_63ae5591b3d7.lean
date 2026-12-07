-- Prove2me | Theorems.hex_4f.hex_13.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_cut_core_63ae5591b3d7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_cut_core_63ae5591b3d7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:41.25613+00:00
-- url     : https://prove2.me/theorems/4f13a71b-d5cb-5297-9b83-e781e963e476
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Conj Adapted cut core 63ae5591b3d7: P2 M Global Theory Companion Theory Hypotheses  Conj Adapted cut core 63ae5591b3d7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Conj Adapted cut core 63ae5591b3d7 construction uses the P2 M Global Theory Companion Theory Hypotheses  Conj Adapted cut core 63ae5591b3d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L100-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L100-L124

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {R : Type*} [Ring R] {n m : ℕ} {G W : Matrix (Fin n) (Fin n) R}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_cut_core_63ae5591b3d7 {l d : ℕ} (hlm : l + d ≤ m) (h2 : 2 * m ≤ n) (hG : GramShape m G) (hGW : G * W = 1) (hWG : W * G = 1)
    (p q a b : Fin n) (hpq : ∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = n ∨ e + l = n) ∧ p.val < e ∧ e ≤ q.val)
    (hne : W a q * G p b ≠ 0) :
    ∃ e : ℕ, (e = l ∨ e = l + d ∨ e + l + d = n ∨ e + l = n) ∧ a.val < e ∧ e ≤ b.val := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConjAdapted».«cut_core» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_cut_core_63ae5591b3d7
