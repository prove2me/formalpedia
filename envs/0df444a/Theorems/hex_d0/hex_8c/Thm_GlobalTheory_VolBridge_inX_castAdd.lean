-- Prove2me | Theorems.hex_d0.hex_8c.Thm_GlobalTheory_VolBridge_inX_castAdd
-- name    : GlobalTheory.VolBridge.inX_castAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:57:35.024055+00:00
-- url     : https://prove2.me/theorems/d08c3970-f008-5d24-b22f-ca103ede0ba7
-- title:
--   Vol Bridge: in X cast Add
-- statement:
--   The Vol Bridge construction uses the in X cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemMirabolicProjectionIffColSpaceAutToLocalGL.lean#L11-L12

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

theorem GlobalTheory.VolBridge.inX_castAdd (v : Sp E M) (i : Fin M) : Loc.inX E M c' v (Fin.castAdd c' i) = v i := by sorry
