-- Prove2me | Theorems.hex_7e.hex_36.Thm_GlobalTheory_PDivGroup_mem_kerIdeal_of_app_eq_zero
-- name    : GlobalTheory.PDivGroup.mem_kerIdeal_of_app_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:19:42.99033+00:00
-- url     : https://prove2.me/theorems/7e36bbba-f173-5de1-9a85-40316cdd0d40
-- title:
--   PDiv Group: mem ker Ideal of app eq zero
-- statement:
--   The PDiv Group construction uses the mem ker Ideal of app eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelIdealOfAppEqZeroField.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKernelIdealOfAppEqZeroField.lean#L49-L61

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMapEqSelfOfInjectiveFiniteHopf
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelIdealOfAppEqZeroField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.mem_kerIdeal_of_app_eq_zero : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (G H : PDivGroup p K) (f : G ⟶ H) (g : H ⟶ G), f ≫ g = (p : ℤ_[p]) • 𝟙 G →
    g ≫ f = (p : ℤ_[p]) • 𝟙 H → ∀ a : G.A 1, g.app 1 a = 0 → a ∈ kerIdeal (f.app 1) := by sorry
