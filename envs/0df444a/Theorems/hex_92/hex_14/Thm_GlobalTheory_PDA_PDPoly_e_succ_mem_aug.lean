-- Prove2me | Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
-- name    : GlobalTheory.PDA.PDPoly.e_succ_mem_aug
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:14:03.036253+00:00
-- url     : https://prove2.me/theorems/9214055e-2abd-5687-b79a-63270ca3c10e
-- title:
--   PDPoly: e succ mem aug
-- statement:
--   The PDPoly construction uses the e succ mem aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L160-L162

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg

theorem GlobalTheory.PDA.PDPoly.e_succ_mem_aug (Q : _root_.GlobalTheory.PDA.PDPoly B)
    (n : ℕ) : Q.e (n + 1) ∈ Q.aug := by sorry
