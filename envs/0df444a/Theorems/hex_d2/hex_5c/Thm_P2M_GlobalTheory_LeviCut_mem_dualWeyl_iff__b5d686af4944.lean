-- Prove2me | Theorems.hex_d2.hex_5c.Thm_P2M_GlobalTheory_LeviCut_mem_dualWeyl_iff__b5d686af4944
-- name    : P2M_GlobalTheory_LeviCut_mem_dualWeyl_iff__b5d686af4944
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:21.174476+00:00
-- url     : https://prove2.me/theorems/d25caca9-ed91-53e6-89d4-fa1f3fa97dff
-- title:
--   P2 M Global Theory Levi Cut mem dual Weyl iff  b5d686af4944: P2 M Global Theory Levi Cut mem dual Weyl iff  b5d686af4944
-- statement:
--   The P2 M Global Theory Levi Cut mem dual Weyl iff  b5d686af4944 construction uses the P2 M Global Theory Levi Cut mem dual Weyl iff  b5d686af4944 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeSubstIncreasingMapStable.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeSubstIncreasingMapStable.lean#L29-L34

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeSubstIncreasingMapStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem P2M_GlobalTheory_LeviCut_mem_dualWeyl_iff__b5d686af4944 {R : Type} [CommRing R] {r n : ℕ} {ν : Fin n → ℕ}
    {f : MvPolynomial (Fin r × Fin n) R} :
    f ∈ dualWeyl R r n ν ↔ IsWeightedHomogeneous (colW r n) f ν ∧
      ∀ l j : Fin n, l < j → colAddGen R l j f = rename some f := by sorry

alias «GlobalTheory».«LeviCut».«mem_dualWeyl_iff'» := P2M_GlobalTheory_LeviCut_mem_dualWeyl_iff__b5d686af4944
