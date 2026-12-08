-- Prove2me | Theorems.hex_aa.hex_a2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_middle_core_3af35de01058
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_middle_core_3af35de01058
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:13:23.949872+00:00
-- url     : https://prove2.me/theorems/aaa263f7-35ce-51f2-be5d-a4cb291abbf9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame middle core 3af35de01058: P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame middle core 3af35de01058
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame middle core 3af35de01058 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame middle core 3af35de01058 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterLocalNontrivial.lean#L15-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterLocalNontrivial.lean#L15-L84

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormBlockEmbLeftInvariant
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_f5.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterLocalNontrivial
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.ComplFrame

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_middle_core_3af35de01058 {K : Type} [Field K] {n r a d : ℕ} (hd : a + d + a = n)
    (C Ci : Matrix (Fin n) (Fin n) K) (hCi : Ci * C = 1)
    (M : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin r) (Fin n) K) (hL : L * M = 1)
    (hout : ∀ (b : Fin n) (j : Fin r), (b.val < a ∨ n ≤ b.val + a) → (Ci * M) b j = 0)
    (P : Matrix (Fin r) (Fin d) K)
    (hP : ∀ (i : Fin n) (t : Fin d), (M * P) i t = C i ⟨a + t.val, by omega⟩) :
    ∃ hdim : a + r + a = n, ∃ B Bi : Matrix (Fin r) (Fin r) K, B * Bi = 1 ∧
      ∀ (i : Fin n) (j : Fin r), M i j = ∑ t : Fin r, C i (⟨a + t.val, by omega⟩ : Fin n) * B t j := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«ComplFrame».«middle_core» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_middle_core_3af35de01058
