-- Prove2me | Theorems.hex_93.hex_f6.Thm_P2M_GlobalTheory_TwistLabel_teich_zero__627f051f7f2d
-- name    : P2M_GlobalTheory_TwistLabel_teich_zero__627f051f7f2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:44:23.70249+00:00
-- url     : https://prove2.me/theorems/93f6d978-ec36-53cf-bc09-7207371d6efe
-- title:
--   P2 M Global Theory Twist Label teich zero  627f051f7f2d: P2 M Global Theory Twist Label teich zero  627f051f7f2d
-- statement:
--   The P2 M Global Theory Twist Label teich zero  627f051f7f2d construction uses the P2 M Global Theory Twist Label teich zero  627f051f7f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L6-L13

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

theorem P2M_GlobalTheory_TwistLabel_teich_zero__627f051f7f2d {g : ℕ} [Fact g.Prime] (t : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y, x ≠ 0 → y ≠ 0 → t x = t y → x = y) : t 0 = 0 := by sorry

alias «GlobalTheory».«TwistLabel».«teich_zero'» := P2M_GlobalTheory_TwistLabel_teich_zero__627f051f7f2d
