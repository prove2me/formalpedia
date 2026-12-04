-- Prove2me | Theorems.hex_76.hex_45.Thm_UpperTheory_V_Af_Gk_conjFn_apply
-- name    : UpperTheory.V.Af.Gk.conjFn_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:35:58.803549+00:00
-- url     : https://prove2.me/theorems/7645116c-ac22-5f61-aca7-79739acd0547
-- title:
--   Gk: conj Fn apply
-- statement:
--   The Gk construction uses the conj Fn apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L34-L34

import Mathlib
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host UpperTheory.V.TR
open GlobalTheory.CuspRep (GA Af invT locGL)
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Gk
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}

theorem UpperTheory.V.Af.Gk.conjFn_apply (φ : Sm E a) (g : GA E a) : (conjFn E a φ).1 g = starRingEnd ℂ (φ.1 g) := by sorry

attribute [defeq] UpperTheory.V.Af.Gk.conjFn_apply
