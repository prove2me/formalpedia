-- Prove2me | Theorems.hex_ba.hex_ea.Thm_GlobalTheory_PDiv_iterRelFrob_tmul
-- name    : GlobalTheory.PDiv.iterRelFrob_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:55:24.480326+00:00
-- url     : https://prove2.me/theorems/baeaec00-396e-53a1-9496-28bb64d7dcc6
-- title:
--   PDiv: iter Rel Frob tmul
-- statement:
--   The PDiv construction uses the iter Rel Frob tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeFrobeniusKernelMulSpanPrimePowers.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeFrobeniusKernelMulSpanPrimePowers.lean#L81-L82

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeFrobeniusKernelMulSpanPrimePowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv
variable (p : ℕ) [hp : Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H]
  [HopfAlgebra K H] (r : ℕ)

theorem GlobalTheory.PDiv.iterRelFrob_tmul (c : K) (a : H) : iterRelFrob p K H r (c ⊗ₜ a) = c • a ^ p ^ r := by sorry
