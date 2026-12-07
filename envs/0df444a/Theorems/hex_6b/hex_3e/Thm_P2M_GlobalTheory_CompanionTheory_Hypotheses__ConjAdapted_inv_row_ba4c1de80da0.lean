-- Prove2me | Theorems.hex_6b.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:28.240184+00:00
-- url     : https://prove2.me/theorems/6b3ea4c5-ec29-5227-ab40-c5cb3e9aa3a2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Conj Adapted inv row ba4c1de80da0: P2 M Global Theory Companion Theory Hypotheses  Conj Adapted inv row ba4c1de80da0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Conj Adapted inv row ba4c1de80da0 construction uses the P2 M Global Theory Companion Theory Hypotheses  Conj Adapted inv row ba4c1de80da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L40-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L40-L67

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
variable {R : Type*} [Ring R] {n m : ℕ} {G W : Matrix (Fin n) (Fin n) R}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0 (h2 : 2 * m ≤ n) (hG : GramShape m G) (hGW : G * W = 1) (a q : Fin n) (ha : Outer m a)
    (hne : W a q ≠ 0) : a.val + q.val + 1 = n := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConjAdapted».«inv_row» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_row_ba4c1de80da0
