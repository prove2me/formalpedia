-- Prove2me | Theorems.hex_b7.hex_1c.Thm_GlobalTheory_InertZeta_mem_rowLat
-- name    : GlobalTheory.InertZeta.mem_rowLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T16:26:05.191832+00:00
-- url     : https://prove2.me/theorems/b71c4a6b-c2d3-469c-99c7-cf83e931045d
-- title:
--   Inert Zeta: mem row Lat
-- statement:
--   The Inert Zeta construction uses the mem row Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasLenOfLatLen.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasLenOfLatLen.lean#L101-L108

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix MeasureTheory GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.InertZeta.mem_rowLat {ι : Type} [Fintype ι] {M : Matrix ι (Fin n) L} {w : Fin n → L} :
    w ∈ rowLat M ↔ ∃ ρ : ι → L, (∀ i, ρ i ∈ intL L) ∧ w = ρ ᵥ* M := by sorry
