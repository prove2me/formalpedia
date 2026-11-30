-- Prove2me | Theorems.hex_a1.hex_b2.Thm_GlobalTheory_Harm_exists_xMinor_eq_smul
-- name    : GlobalTheory.Harm.exists_xMinor_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:36.054186+00:00
-- url     : https://prove2.me/theorems/a1b213b3-86f2-4e7e-a954-fb51ff7e8b41
-- title:
--   Harm: exists x Minor eq smul
-- statement:
--   The Harm construction uses the exists x Minor eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L187-L191

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]

theorem GlobalTheory.Harm.exists_xMinor_eq_smul (t : T) (i : Fin p) {ε ε' : Fin p → κ → R}
    (h : ∀ a, ε a ∈ Submodule.span R (ε' '' Set.Iic a)) :
    ∃ r : R, (xMinor t i ε : Poly R T p q κ) = r • xMinor t i ε' := by sorry
