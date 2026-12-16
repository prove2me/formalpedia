-- Prove2me | Theorems.hex_b3.hex_a1.Thm_GlobalTheory_WeylShift_mem_weyl_add
-- name    : GlobalTheory.WeylShift.mem_weyl_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:46:15.216577+00:00
-- url     : https://prove2.me/theorems/b3a1e2af-2ed4-5c95-8731-18ca14c717ab
-- title:
--   Weyl Shift: mem weyl add
-- statement:
--   The Weyl Shift construction uses the mem weyl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylLatticeAddIffDetPowMul.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylLatticeAddIffDetPowMul.lean#L145-L157

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_02.hex_ed.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylRowDivStable
import Definitions.hex_eb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylLatticeAddIffDetPowMul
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
open Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
open GlobalTheory GlobalTheory.WeylShift
variable (R : Type) [CommRing R]

theorem GlobalTheory.WeylShift.mem_weyl_add (R : Type) [CommRing R] (n k : ℕ) (ν : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) R) :
    f ∈ weyl R n n le_rfl (fun a => ν a + k) ↔ ∃ g ∈ weyl R n n le_rfl ν, f = detPol R n ^ k * g := by sorry
