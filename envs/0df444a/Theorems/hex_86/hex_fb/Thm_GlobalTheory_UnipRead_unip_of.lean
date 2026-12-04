-- Prove2me | Theorems.hex_86.hex_fb.Thm_GlobalTheory_UnipRead_unip_of
-- name    : GlobalTheory.UnipRead.unip_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:22.179518+00:00
-- url     : https://prove2.me/theorems/86fb2f88-3c4d-5b79-9eed-398200dc6ea7
-- title:
--   Unip Read: unip of
-- statement:
--   The Unip Read construction uses the unip of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L78-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean#L78-L101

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

theorem GlobalTheory.UnipRead.unip_of {x : (Fin (M + c) → E) ≃ₗ[E] (Fin (M + c) → E)} (hR : Loc.R1cond E M c x)
    (hX : x ∈ Loc.fixX E M c) : Unip x := by sorry
