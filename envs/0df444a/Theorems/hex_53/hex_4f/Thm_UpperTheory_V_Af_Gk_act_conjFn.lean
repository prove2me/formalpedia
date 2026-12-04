-- Prove2me | Theorems.hex_53.hex_4f.Thm_UpperTheory_V_Af_Gk_act_conjFn
-- name    : UpperTheory.V.Af.Gk.act_conjFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:39:41.409647+00:00
-- url     : https://prove2.me/theorems/534f7d55-8561-5b89-b650-cfb49641dd1c
-- title:
--   Gk: act conj Fn
-- statement:
--   The Gk construction uses the act conj Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L38-L46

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

theorem UpperTheory.V.Af.Gk.act_conjFn (o : Op E a) (φ : Sm E a) : act o (conjFn E a φ) = conjFn E a (act o φ) := by sorry
