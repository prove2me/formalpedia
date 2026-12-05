-- Prove2me | Theorems.hex_53.hex_8c.Thm_GlobalTheory_VolBridge_locHom_extX
-- name    : GlobalTheory.VolBridge.locHom_extX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:58.87512+00:00
-- url     : https://prove2.me/theorems/538c48c5-62b8-5209-9731-f5c29de42b00
-- title:
--   Vol Bridge: loc Hom ext X
-- statement:
--   The Vol Bridge construction uses the loc Hom ext X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L62-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L62-L102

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
variable {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}
  (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)

theorem GlobalTheory.VolBridge.locHom_extX (y : Sp E M ≃ₗ[E] Sp E M) :
    locHom ι e (extX c' y) = embX c (locHom ι (eX e hcc he) y) := by sorry
