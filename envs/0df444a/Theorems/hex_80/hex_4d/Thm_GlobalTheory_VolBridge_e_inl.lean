-- Prove2me | Theorems.hex_80.hex_4d.Thm_GlobalTheory_VolBridge_e_inl
-- name    : GlobalTheory.VolBridge.e_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:15.590865+00:00
-- url     : https://prove2.me/theorems/804de76c-fda5-543a-8eb8-a454bf78f407
-- title:
--   Vol Bridge: e inl
-- statement:
--   The Vol Bridge construction uses the e inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L30-L30

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_dd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemMirabolicProjectionIffColSpaceAutToLocalGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
open GlobalTheory GlobalTheory.VolBridge
variable {E : Type} [Field E] {M c' : ℕ}
variable {A : Type} {c : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c)
  (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)
include he

theorem GlobalTheory.VolBridge.e_inl (a : A) : e (Sum.inl a) = Fin.castAdd c' (eX e hcc he a) := by sorry
