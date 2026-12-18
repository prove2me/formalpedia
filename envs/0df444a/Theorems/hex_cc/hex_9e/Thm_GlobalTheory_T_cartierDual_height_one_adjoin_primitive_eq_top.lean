-- Prove2me | Theorems.hex_cc.hex_9e.Thm_GlobalTheory_T_cartierDual_height_one_adjoin_primitive_eq_top
-- name    : GlobalTheory.T.cartierDual_height_one_adjoin_primitive_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:40:57.93264+00:00
-- url     : https://prove2.me/theorems/cc9efbdf-f343-5d5d-97e3-deddfb07f985
-- title:
--   T: cartier Dual height one adjoin primitive eq top
-- statement:
--   The T construction uses the cartier Dual height one adjoin primitive eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualHeightOneAdjoinPrimitiveEqTopStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualHeightOneAdjoinPrimitiveEqTopStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTop
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_de.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartierDual_height_one_adjoin_primitive_eq_top : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [Module.Finite K H], (∀ a ∈ augIdeal K H, a ^ p = 0) → Algebra.adjoin K {φ : CartierDual K H | cobOne K (CartierDual K H) φ = 0} = ⊤ := by sorry
