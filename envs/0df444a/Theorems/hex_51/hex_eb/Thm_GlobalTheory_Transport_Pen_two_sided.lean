-- Prove2me | Theorems.hex_51.hex_eb.Thm_GlobalTheory_Transport_Pen_two_sided
-- name    : GlobalTheory.Transport.Pen.two_sided
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:08:54.985781+00:00
-- url     : https://prove2.me/theorems/51eb3e23-9cbb-563f-83c8-30fecaad4f8f
-- title:
--   Pen: two sided
-- statement:
--   The Pen construction uses the two sided property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L78-L86

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open Matrix
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {a b c : ℕ}
variable {v}

theorem GlobalTheory.Transport.Pen.two_sided {A : Matrix (Fin a) (Fin a) k} {B : Matrix (Fin b) (Fin b) k} {X Z : Matrix (Fin a) (Fin b) k}
    (hA : Lt v (A - 1)) (hB : Lt v (B - 1)) (e : A * X = Z * B) : (Le v X ↔ Le v Z) ∧ (Le v X → Lt v (X - Z)) := by sorry
