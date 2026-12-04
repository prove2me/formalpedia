-- Prove2me | Theorems.hex_55.hex_ab.Thm_GlobalTheory_T_unramified_over_finExt_of_finite_inertia_image
-- name    : GlobalTheory.T.unramified_over_finExt_of_finite_inertia_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:25.060479+00:00
-- url     : https://prove2.me/theorems/55ab0a57-613f-553e-a179-1ecc2886d36e
-- title:
--   T: unramified over fin Ext of finite inertia image
-- statement:
--   The T construction uses the unramified over fin Ext of finite inertia image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedOverFinExtOfFiniteInertiaImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedOverFinExtOfFiniteInertiaImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOverFinExtOfFiniteInertiaImage
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOverFinExtOfFiniteInertiaImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramified_over_finExt_of_finite_inertia_image : ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)), IsRat r ρ → (ρ '' (IK K : Set ↥(GK K))).Finite → ∃ (K' : FinExt l) (hK : K.1 ≤ K'.1), (∀ g ∈ IK K', ρ ⟨g, GK_le hK g.2⟩ = 1) ∧ ∀ (g : ↥(GK K')) i j, ‖(((ρ ⟨g, GK_le hK g.2⟩ : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) - (1 : Matrix n n (Om l)) i j‖ < 1 := by sorry
