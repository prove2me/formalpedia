-- Prove2me | Theorems.hex_da.hex_31.Thm_GlobalTheory_CentValHom_exists_eigenbasis
-- name    : GlobalTheory.CentValHom.exists_eigenbasis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:56.783883+00:00
-- url     : https://prove2.me/theorems/da31348e-4543-47f8-9b74-ad0592a983e2
-- title:
--   Cent Val Hom: exists eigenbasis
-- statement:
--   The Cent Val Hom construction uses the exists eigenbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernel.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernel.lean#L24-L40

import Mathlib
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped Classical
open GlobalTheory GlobalTheory.CentValHom

theorem GlobalTheory.CentValHom.exists_eigenbasis {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (lam : Fin n → F)
    (hlam : Function.Injective lam) (hroot : ∀ j, A.charpoly.IsRoot (lam j)) :
    ∃ U : Matrix (Fin n) (Fin n) F, IsUnit U.det ∧ A * U = U * diagonal lam := by sorry
