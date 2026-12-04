-- Prove2me | Theorems.hex_6f.hex_0e.Thm_UpperTheory_V_Af_Gk_conjFn_conjFn
-- name    : UpperTheory.V.Af.Gk.conjFn_conjFn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:36:19.300383+00:00
-- url     : https://prove2.me/theorems/6f0e40d0-6843-5b11-8c38-25d42dcdfb03
-- title:
--   Gk: conj Fn conj Fn
-- statement:
--   The Gk construction uses the conj Fn conj Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L36-L36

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

theorem UpperTheory.V.Af.Gk.conjFn_conjFn (φ : Sm E a) : conjFn E a (conjFn E a φ) = φ := by sorry
