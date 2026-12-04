-- Prove2me | Theorems.hex_73.hex_76.Thm_GlobalTheory_GK_finite_image_of_trivial_on_open
-- name    : GlobalTheory.GK.finite_image_of_trivial_on_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:55:52.007848+00:00
-- url     : https://prove2.me/theorems/7376f136-d7cc-5f2c-8177-c812ad1de2f9
-- title:
--   GK: finite image of trivial on open
-- statement:
--   The GK construction uses the finite image of trivial on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteImageOfTrivialOnOpen.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteImageOfTrivialOnOpen.lean#L10-L16

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ef.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExtStatement
import Definitions.hex_a5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteOfTrivialOnInfFiniteIndexStatement
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory

theorem GlobalTheory.GK.finite_image_of_trivial_on_open :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (Q : Type) [Group Q] (ρ : ↥(GK K) →* Q)
      (J H : Subgroup ↥(GK K)), IsOpen (H : Set ↥(GK K)) → (∀ g ∈ J, g ∈ H → ρ g = 1) →
      (ρ '' (J : Set ↥(GK K))).Finite := by sorry
