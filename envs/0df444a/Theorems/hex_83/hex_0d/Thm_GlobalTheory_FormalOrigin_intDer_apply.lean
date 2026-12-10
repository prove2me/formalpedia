-- Prove2me | Theorems.hex_83.hex_0d.Thm_GlobalTheory_FormalOrigin_intDer_apply
-- name    : GlobalTheory.FormalOrigin.intDer_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:27:15.170485+00:00
-- url     : https://prove2.me/theorems/830db5fe-87eb-5185-af6e-c9bfb75babe4
-- title:
--   Formal Origin: int Der apply
-- statement:
--   The Formal Origin construction uses the int Der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntDerApply.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntDerApply.lean#L38-L39

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FormalOrigin

theorem GlobalTheory.FormalOrigin.intDer_apply {S A : Type} [CommRing S] [CommRing A] [Algebra S A] (δ : Derivation S A A) (a : A) :
    intDer δ a = δ a := by sorry

attribute [defeq] GlobalTheory.FormalOrigin.intDer_apply
