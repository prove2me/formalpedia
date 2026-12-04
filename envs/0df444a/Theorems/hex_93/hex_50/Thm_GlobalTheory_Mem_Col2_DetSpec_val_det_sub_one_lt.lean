-- Prove2me | Theorems.hex_93.hex_50.Thm_GlobalTheory_Mem_Col2_DetSpec_val_det_sub_one_lt
-- name    : GlobalTheory.Mem.Col2.DetSpec.val_det_sub_one_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:48.142573+00:00
-- url     : https://prove2.me/theorems/93502be5-075e-50b6-a3a1-0f0cdaf3ab8f
-- title:
--   Det Spec: val det sub one lt
-- statement:
--   The Det Spec construction uses the val det sub one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L24-L46

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {n : ℕ}

theorem GlobalTheory.Mem.Col2.DetSpec.val_det_sub_one_lt {M : Matrix (Fin n) (Fin n) K} (h : ∀ i j, v (M i j - (1 : Matrix (Fin n) (Fin n) K) i j) < 1) :
    v (M.det - 1) < 1 := by sorry
