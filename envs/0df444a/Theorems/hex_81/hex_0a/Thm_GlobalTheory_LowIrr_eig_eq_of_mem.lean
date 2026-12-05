-- Prove2me | Theorems.hex_81.hex_0a.Thm_GlobalTheory_LowIrr_eig_eq_of_mem
-- name    : GlobalTheory.LowIrr.eig_eq_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:21.356234+00:00
-- url     : https://prove2.me/theorems/810aca2d-a362-5f90-8f86-d7b4fbb4cb9e
-- title:
--   Low Irr: eig eq of mem
-- statement:
--   The Low Irr construction uses the eig eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L41-L50

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.eig_eq_of_mem {P Q R S : ℕ} {x : ℚ} {f : Pol P Q R S} (hf : f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x)
    (a : Ix P Q) {α : Ln P Q R S →₀ ℕ} (hα : α ∈ f.support) :
    (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) = (x : ℂ) := by sorry
