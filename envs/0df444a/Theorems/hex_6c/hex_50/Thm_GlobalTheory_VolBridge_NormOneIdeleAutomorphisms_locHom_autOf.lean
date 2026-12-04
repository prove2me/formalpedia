-- Prove2me | Theorems.hex_6c.hex_50.Thm_GlobalTheory_VolBridge_NormOneIdeleAutomorphisms_locHom_autOf
-- name    : GlobalTheory.VolBridge.NormOneIdeleAutomorphisms.locHom_autOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:06:08.02009+00:00
-- url     : https://prove2.me/theorems/6c503c4d-23d5-5f54-8b2a-d15f6c79cc3f
-- title:
--   Norm One Idele Automorphisms: loc Hom aut Of
-- statement:
--   The Norm One Idele Automorphisms construction uses the loc Hom aut Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsN1LocalHomMemOpen.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsN1LocalHomMemOpen.lean#L89-L93

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_3a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsN1LocalHomMemOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.VolBridge GlobalTheory.VolBridge.NormOneIdeleAutomorphisms
variable {E : Type} [Field E] {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}

theorem GlobalTheory.VolBridge.NormOneIdeleAutomorphisms.locHom_autOf {k : Type} [Field k] (ι : E →+* k) (e : A ⊕ Fin c ≃ Fin (M + c')) (g : GL (A ⊕ Fin c) E) :
    (locHom ι e (autOf e g)).val = g.val.map ι := by sorry
