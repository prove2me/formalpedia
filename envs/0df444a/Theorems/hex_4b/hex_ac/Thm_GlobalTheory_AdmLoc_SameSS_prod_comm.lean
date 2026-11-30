-- Prove2me | Theorems.hex_4b.hex_ac.Thm_GlobalTheory_AdmLoc_SameSS_prod_comm
-- name    : GlobalTheory.AdmLoc.SameSS.prod_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:47:25.794479+00:00
-- url     : https://prove2.me/theorems/4bacbeea-1575-5349-b7b4-66f23c0fceac
-- title:
--   Same SS: prod comm
-- statement:
--   The Same SS construction uses the prod comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfSmulEqZero.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfSmulEqZero.lean#L88-L91

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Theorems.hex_fa.hex_3f.Thm_GlobalTheory_AdmLoc_SameFactors_prod_comm
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations
open scoped Pointwise
variable {O G : Type} [CommRing O] [Group G] {M : Type} [AddCommGroup M] [Module O M]
variable {π : Representation O G M}

theorem GlobalTheory.AdmLoc.SameSS.prod_comm {A C : Type} [AddCommGroup A] [Module O A] [AddCommGroup C] [Module O C]
    (α : Representation O G A) (γ : Representation O G C) (hA : IsFiniteLength O A) (hC : IsFiniteLength O C) :
    SameSS (α.prod γ) (γ.prod α) := by sorry
