-- Prove2me | Theorems.hex_d3.hex_12.Thm_P2M_GlobalTheory_TwistLabel_teich_injective__8e576a940421
-- name    : P2M_GlobalTheory_TwistLabel_teich_injective__8e576a940421
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:44:17.138497+00:00
-- url     : https://prove2.me/theorems/d312c8be-3ce0-5cb1-94c2-d98ea057a704
-- title:
--   P2 M Global Theory Twist Label teich injective  8e576a940421: P2 M Global Theory Twist Label teich injective  8e576a940421
-- statement:
--   The P2 M Global Theory Twist Label teich injective  8e576a940421 construction uses the P2 M Global Theory Twist Label teich injective  8e576a940421 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L15-L25

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTwistMultipliesRootsOfTameLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.TwistLabel

theorem P2M_GlobalTheory_TwistLabel_teich_injective__8e576a940421 {g : ℕ} [Fact g.Prime] (t : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y, x ≠ 0 → y ≠ 0 → t x = t y → x = y) : Function.Injective t := by sorry

alias «GlobalTheory».«TwistLabel».«teich_injective'» := P2M_GlobalTheory_TwistLabel_teich_injective__8e576a940421
