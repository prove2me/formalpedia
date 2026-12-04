-- Prove2me | Theorems.hex_63.hex_03.Thm_GlobalTheory_T_finite_image_of_trivial_on_inf_isOpen
-- name    : GlobalTheory.T.finite_image_of_trivial_on_inf_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:59.617044+00:00
-- url     : https://prove2.me/theorems/63034af8-f414-5f65-8f69-792d88f5d184
-- title:
--   T: finite image of trivial on inf is Open
-- statement:
--   The T construction uses the finite image of trivial on inf is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteImageOfTrivialOnOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteImageOfTrivialOnOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpen
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpenStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_image_of_trivial_on_inf_isOpen : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (Q : Type) [Group Q] (ρ : ↥(GK K) →* Q) (J H : Subgroup ↥(GK K)), IsOpen (H : Set ↥(GK K)) → (∀ g ∈ J, g ∈ H → ρ g = 1) → (ρ '' (J : Set ↥(GK K))).Finite := by sorry
