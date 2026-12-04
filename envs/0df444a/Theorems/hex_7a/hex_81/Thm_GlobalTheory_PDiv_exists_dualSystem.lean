-- Prove2me | Theorems.hex_7a.hex_81.Thm_GlobalTheory_PDiv_exists_dualSystem
-- name    : GlobalTheory.PDiv.exists_dualSystem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:28.00087+00:00
-- url     : https://prove2.me/theorems/7a816d39-b8ca-575e-acfb-d368c87dedef
-- title:
--   PDiv: exists dual System
-- statement:
--   The PDiv construction uses the exists dual System property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L17-L23

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R A : Type} [CommRing R] [CommRing A]

theorem GlobalTheory.PDiv.exists_dualSystem (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ s : Finset (CartierDual R M × M), ∀ a, ∑ i ∈ s, i.1 a • i.2 = a := by sorry
