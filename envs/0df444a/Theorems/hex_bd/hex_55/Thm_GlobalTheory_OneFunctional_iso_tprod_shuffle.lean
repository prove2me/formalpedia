-- Prove2me | Theorems.hex_bd.hex_55.Thm_GlobalTheory_OneFunctional_iso_tprod_shuffle
-- name    : GlobalTheory.OneFunctional.iso_tprod_shuffle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:42.464919+00:00
-- url     : https://prove2.me/theorems/bd55b106-b192-5c90-9533-3b846b638d30
-- title:
--   One Functional: iso tprod shuffle
-- statement:
--   The One Functional construction uses the iso tprod shuffle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorRepresentationIntertwinerCompat.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorRepresentationIntertwinerCompat.lean#L59-L75

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_33.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorRepresentationIntertwinerCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.iso_tprod_shuffle {Γ A B C D : Type} [Monoid Γ] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] (a : Representation ℂ Γ A) (b : Representation ℂ Γ B)
    (c : Representation ℂ Γ C) (d : Representation ℂ Γ D) :
    Iso ((a.tprod c).tprod (b.tprod d)) (a.tprod (b.tprod (c.tprod d))) := by sorry
