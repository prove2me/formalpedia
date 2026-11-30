-- Prove2me | Theorems.hex_66.hex_bc.Thm_GlobalTheory_Amitsur_det_sum_smul_mem
-- name    : GlobalTheory.Amitsur.det_sum_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:07.121812+00:00
-- url     : https://prove2.me/theorems/66bc8122-d8c4-53aa-bb08-e216b40f12cd
-- title:
--   Amitsur: det sum smul mem
-- statement:
--   The Amitsur construction uses the det sum smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L103-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L103-L149

import Mathlib
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemOfCharpolyCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
open GlobalTheory.Amitsur
open Matrix Polynomial

theorem GlobalTheory.Amitsur.det_sum_smul_mem {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (T : Subring R) (S : Set (Matrix ι ι R)) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hchar : ∀ a ∈ S, ∀ j, a.charpoly.coeff j ∈ T)
    (F : Finset κ) (c : κ → R) (s : κ → Matrix ι ι R) (hc : ∀ k, c k ∈ T) (hs : ∀ k, s k ∈ S) :
    (∑ k ∈ F, c k • s k).det ∈ T := by sorry
