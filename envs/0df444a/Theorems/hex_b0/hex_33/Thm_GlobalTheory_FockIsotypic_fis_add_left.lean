-- Prove2me | Theorems.hex_b0.hex_33.Thm_GlobalTheory_FockIsotypic_fis_add_left
-- name    : GlobalTheory.FockIsotypic.fis_add_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:09:02.870052+00:00
-- url     : https://prove2.me/theorems/b033b530-7ad0-4842-bb3c-2acfa6a1ae2c
-- title:
--   Fock Isotypic: fis add left
-- statement:
--   The Fock Isotypic construction uses the fis add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FisSelfReNonneg.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FisSelfReNonneg.lean#L50-L52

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

theorem GlobalTheory.FockIsotypic.fis_add_left (P P' Q : MvPolynomial σ ℂ) : fis (P + P') Q = fis P Q + fis P' Q := by sorry
