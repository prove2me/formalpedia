-- Prove2me | Theorems.hex_a7.hex_7b.Thm_QuantumLTF_Membership_Supplement_prepare_one_flag
-- name    : QuantumLTF.Membership.Supplement.prepare_one_flag
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:27.513973+00:00
-- url     : https://prove2.me/theorems/a77bf742-ad7d-57f4-ae64-654d5e6cc890
-- title:
--   One reversible gate prepares the comparison flag
-- statement:
--   One reversible gate prepares the comparison flag.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives

open Classical in
theorem QuantumLTF.Membership.Supplement.prepare_one_flag {m : ℕ} (i : Fin m) :
    ∃ C : Circuit gatesRev m, C.size = 1 ∧
      ∀ z : Qubits m, act C.unitary (ket z) = ket (Function.update z i (!z i)) := by sorry
