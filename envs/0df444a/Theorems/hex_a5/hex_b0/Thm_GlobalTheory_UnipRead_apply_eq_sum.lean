-- Prove2me | Theorems.hex_a5.hex_b0.Thm_GlobalTheory_UnipRead_apply_eq_sum
-- name    : GlobalTheory.UnipRead.apply_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:27.343798+00:00
-- url     : https://prove2.me/theorems/a5b01971-9505-5c93-958a-3d390e58f216
-- title:
--   Unip Read: apply eq sum
-- statement:
--   The Unip Read construction uses the apply eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L20-L29

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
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
open GlobalTheory GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}

theorem GlobalTheory.UnipRead.apply_eq_sum (x : (Fin (M + c) → E) ≃ₗ[E] (Fin (M + c) → E)) (w : Fin (M + c) → E) (l : Fin (M + c)) :
    x w l = ∑ v, w v * x (Pi.single v 1) l := by sorry
