-- Prove2me | Theorems.hex_8e.hex_f8.Thm_GlobalTheory_FockIsotypic_fis_smul_left
-- name    : GlobalTheory.FockIsotypic.fis_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:56:59.801798+00:00
-- url     : https://prove2.me/theorems/8ef8b8df-cd4c-4e78-a203-428e08c9f1fc
-- title:
--   Fock Isotypic: fis smul left
-- statement:
--   The Fock Isotypic construction uses the fis smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FisSelfReNonneg.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FisSelfReNonneg.lean#L54-L56

import Mathlib
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_5d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FisSelfReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.FockIsotypic
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.FockIsotypic.fis_smul_left (c : ℂ) (P Q : MvPolynomial σ ℂ) : fis (c • P) Q = c * fis P Q := by sorry
